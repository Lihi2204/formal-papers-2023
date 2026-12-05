module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Crane, Brian Lavallee, Blair D.
   Sullivan, Nate Veldt, "Overlapping and Robust Edge-Colored Clustering in Hypergraphs",
   arXiv:2305.17598, https://arxiv.org/abs/2305.17598. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17598.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Programming Relaxations and Bicriteria Rounding Algorithms

Formalization of Section 4.2 (Theorems `thm:LLP`, `thm:GLP`, `thm:RLP`, threshold rounding
properties Eqs. (7)–(10), parameter specializations, and the Robust ECC LP integrality gap example)
of *Overlapping and Robust Edge-Colored Clustering in Hypergraphs* (`arXiv:2305.17598`).

## Main definitions

- `LocalLPSolution`, `IsOptimalLocalLP`, `localLPRound`: LP relaxation Eq. (5) for Local ECC and
  its threshold rounding scheme.
- `thresholdRound`: the threshold rounding operator `⌊x⌉_δ` (Eq. (7)).
- `GlobalLPSolution`, `IsOptimalGlobalLP`, `globalLPThreshold`, `globalLPRound`,
  `globalLPRoundPadded`: LP relaxation Eq. (6) for Global ECC and its rounding scheme.
- `RobustLPSolution`, `IsOptimalRobustLP`, `robustLPDeleted`, `robustLPRound`,
  `robustLPRoundPadded`: LP relaxation Eq. (11) for Robust ECC and its rounding scheme.

## Main results

- `localLP_bicriteria_approx` (`thm:LLP`), `localLP_single_criteria_approx`,
  `localLP_half_approx`: `(1/(1-ρ), 1/ρ - 1/b)` bicriteria approximation for Local ECC,
  single-criteria `(b+1)`-approximation at `ρ = b/(b+1)`, and `(2, 2 - 1/b)` at `ρ = 1/2`.
- `le_thresholdRound_add`, `thresholdRound_le_add`, `thresholdRound_le_div`: Eqs. (8)–(10).
- `globalLP_bicriteria_approx` (`thm:GLP`), `globalLP_bicriteria_approx_padded`,
  `globalLP_half_approx`: `((b+2)/(1-δ) + 1, 1/δ)` bicriteria approximation for Global ECC and
  `(2b + 5, 2)` specialization at `δ = 1/2`.
- `robustLP_bicriteria_approx` (`thm:RLP`), `robustLP_bicriteria_approx_padded`,
  `robustLP_one_third_approx`, `robustLP_one_fourth_approx`: `(2/(1-2ε), 1/ε)` bicriteria
  approximation for Robust ECC and `(6, 3)`, `(4, 4)` specializations.
- `robustLP_unbounded_integrality_gap`: the 4-node, 2-hyperedge `b = 1` instance with optimal
  Robust ECC cost `1` and LP relaxation value `0`.
-/

public section

namespace Papers.arxiv_2305_17598

section LocalLP

variable {V E C : Type*}

/-- A feasible solution to the Local ECC linear programming relaxation Eq. (5). -/
structure LocalLPSolution (H : EdgeColoredHypergraph V E C) (b : ℕ) where
  /-- Node-color distance variable `x_v^c ∈ [0, 1]`. -/
  xv : V → C → ℝ
  /-- Edge mistake variable `x_e ∈ [0, 1]`. -/
  xe : E → ℝ
  /-- Nonnegativity of `x_v^c`. -/
  xv_nonneg : ∀ v ∈ H.verts, ∀ c ∈ H.colors, 0 ≤ xv v c
  /-- Upper bound `x_v^c ≤ 1`. -/
  xv_le_one : ∀ v ∈ H.verts, ∀ c ∈ H.colors, xv v c ≤ 1
  /-- Nonnegativity of `x_e`. -/
  xe_nonneg : ∀ e ∈ H.edges, 0 ≤ xe e
  /-- Upper bound `x_e ≤ 1`. -/
  xe_le_one : ∀ e ∈ H.edges, xe e ≤ 1
  /-- Local budget constraint `∑_{c ∈ [k]} x_v^c ≥ k - b`. -/
  budget_ge : ∀ v ∈ H.verts, (H.colors.card : ℝ) - (b : ℝ) ≤ ∑ c ∈ H.colors, xv v c
  /-- Edge consistency constraint `x_v^{ℓ(e)} ≤ x_e` for all `v ∈ e`. -/
  edge_ge : ∀ e ∈ H.edges, ∀ v ∈ H.inc e, xv v (H.color e) ≤ xe e

/-- The objective value `∑_{e ∈ E} x_e` of a Local ECC LP solution. -/
def LocalLPSolution.obj {H : EdgeColoredHypergraph V E C} {b : ℕ}
    (sol : LocalLPSolution H b) : ℝ :=
  ∑ e ∈ H.edges, sol.xe e

/-- A Local ECC LP solution is optimal if its objective is at most that of every feasible
solution. -/
def IsOptimalLocalLP {H : EdgeColoredHypergraph V E C} {b : ℕ}
    (sol : LocalLPSolution H b) : Prop :=
  ∀ sol' : LocalLPSolution H b, sol.obj ≤ sol'.obj

private theorem sum_notMem_indicator {C : Type*} (S U : Finset C) (hSU : S ⊆ U) :
    (∑ c ∈ U, @ite ℝ (c ∈ S) (Classical.dec _) 0 1) = (U.card : ℝ) - (S.card : ℝ) := by
  classical
  have h1 : ∑ c ∈ U, @ite ℝ (c ∈ S) (Classical.dec _) 0 1 =
      ∑ c ∈ U, if c ∉ S then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases hc : c ∈ S <;> simp [hc]
  have h2 : ∑ c ∈ U, (if c ∉ S then (1 : ℝ) else 0) = ((U.filter fun c ↦ c ∉ S).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    split_ifs <;> simp
  have hdisj : Disjoint S (U.filter fun c ↦ c ∉ S) := by
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    exact (Finset.mem_filter.1 hc₂).2 hc₁
  have hunion : S ∪ (U.filter fun c ↦ c ∉ S) = U := by
    ext c
    simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim (fun hc ↦ hSU hc) And.left,
      fun hc ↦ by by_cases hmem : c ∈ S <;> [exact Or.inl hmem; exact Or.inr ⟨hc, hmem⟩]⟩
  have hcard : S.card + (U.filter fun c ↦ c ∉ S).card = U.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hcardR : (S.card : ℝ) + ((U.filter fun c ↦ c ∉ S).card : ℝ) = (U.card : ℝ) := by
    exact_mod_cast hcard
  rw [h1, h2]
  linarith

/-- Integral relaxation embedding: every feasible Local ECC coloring induces a feasible LP solution
whose objective equals `H.mistakeCount lam`. -/
noncomputable def localLPSolutionOfColoring {H : EdgeColoredHypergraph V E C} {b : ℕ}
    {lam : V → Finset C} (hlam : H.IsLocalColoring b lam) : LocalLPSolution H b where
  xv v c := @ite ℝ (c ∈ lam v) (Classical.dec _) 0 1
  xe e := @ite ℝ (H.IsMistake lam e) (Classical.dec _) 1 0
  xv_nonneg _ _ _ _ := by classical split_ifs <;> norm_num
  xv_le_one _ _ _ _ := by classical split_ifs <;> norm_num
  xe_nonneg _ _ := by classical split_ifs <;> norm_num
  xe_le_one _ _ := by classical split_ifs <;> norm_num
  budget_ge v hv := by
    obtain ⟨hca, hcard⟩ := (H.isLocalColoring_iff b lam).1 hlam
    rw [sum_notMem_indicator (lam v) H.colors ((H.isColorAssignment_iff lam).1 hca v hv)]
    have hle : ((lam v).card : ℝ) ≤ (b : ℝ) := Nat.cast_le.2 (hcard v hv)
    linarith
  edge_ge e _ v hv := by
    classical
    by_cases hc : H.color e ∈ lam v
    · simp only [hc, ↓reduceIte]
      split_ifs <;> norm_num
    · have hmis : H.IsMistake lam e := (H.isMistake_iff lam e).2 ⟨v, hv, hc⟩
      simp only [hc, hmis, ↓reduceIte, le_refl]

/-- The objective of `localLPSolutionOfColoring` equals `H.mistakeCount lam`. -/
theorem localLPSolutionOfColoring_obj {H : EdgeColoredHypergraph V E C} {b : ℕ}
    {lam : V → Finset C} (hlam : H.IsLocalColoring b lam) :
    (localLPSolutionOfColoring hlam).obj = (H.mistakeCount lam : ℝ) := by
  classical
  rw [LocalLPSolution.obj, H.mistakeCount_eq_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  unfold localLPSolutionOfColoring
  dsimp only
  by_cases h : H.IsMistake lam e <;> simp [h]

/-- Every optimal Local ECC LP solution lower-bounds `optLocalMistakes H b`. -/
theorem IsOptimalLocalLP.obj_le_opt {H : EdgeColoredHypergraph V E C} {b : ℕ}
    {sol : LocalLPSolution H b} (hopt : IsOptimalLocalLP sol) :
    sol.obj ≤ (H.optLocalMistakes b : ℝ) := by
  obtain ⟨lam, hlam, heq⟩ := H.exists_isLocalColoring_opt b
  calc sol.obj ≤ (localLPSolutionOfColoring hlam).obj := hopt _
    _ = (H.mistakeCount lam : ℝ) := localLPSolutionOfColoring_obj hlam
    _ = (H.optLocalMistakes b : ℝ) := by rw [heq]

/-- Threshold LP rounding for Local ECC (Theorem `thm:LLP`): assign color `c` to node `v` iff
`x_v^c < 1 - ρ`. -/
noncomputable def localLPRound (H : EdgeColoredHypergraph V E C) {b : ℕ}
    (sol : LocalLPSolution H b) (ρ : ℝ) (v : V) : Finset C := by
  classical
  exact H.colors.filter fun c ↦ sol.xv v c < 1 - ρ

/-- `localLPRound` assigns only colors from `H.colors`. -/
theorem localLPRound_isColorAssignment (H : EdgeColoredHypergraph V E C) {b : ℕ}
    (sol : LocalLPSolution H b) (ρ : ℝ) :
    H.IsColorAssignment (localLPRound H sol ρ) := by
  classical
  rw [H.isColorAssignment_iff]
  intro v _ c hc
  unfold localLPRound at hc
  exact (Finset.mem_filter.1 hc).1

private theorem sum_lt_card_sub_mul_of_lt_threshold {C : Type*}
    {colors S : Finset C} {f : C → ℝ} {τ : ℝ}
    (hSsub : S ⊆ colors) (hSne : S.Nonempty)
    (hS_lt : ∀ c ∈ S, f c < τ) (hle1 : ∀ c ∈ colors, f c ≤ 1) :
    ∑ c ∈ colors, f c < (colors.card : ℝ) - (S.card : ℝ) * (1 - τ) := by
  classical
  have h1 : ∑ c ∈ S, f c < (S.card : ℝ) * τ := by
    calc ∑ c ∈ S, f c < ∑ _c ∈ S, τ := Finset.sum_lt_sum_of_nonempty hSne hS_lt
      _ = (S.card : ℝ) * τ := by rw [Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ c ∈ colors \ S, f c ≤ ((colors \ S).card : ℝ) := by
    calc ∑ c ∈ colors \ S, f c ≤ ∑ _c ∈ colors \ S, (1 : ℝ) :=
          Finset.sum_le_sum fun c hc ↦ hle1 c (Finset.mem_sdiff.1 hc).1
      _ = ((colors \ S).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsum : ∑ c ∈ colors, f c = (∑ c ∈ S, f c) + ∑ c ∈ colors \ S, f c := by
    rw [add_comm, Finset.sum_sdiff hSsub]
  have hcard : (S.card : ℝ) + ((colors \ S).card : ℝ) = (colors.card : ℝ) := by
    have := Finset.card_sdiff_add_card_eq_card hSsub
    have : S.card + (colors \ S).card = colors.card := by omega
    exact_mod_cast this
  linarith

/-- Strict-threshold cardinality bound: if `b ≥ 1`, `ρ ∈ (0, 1)`, and `m = b / ρ` is an integer,
then `localLPRound` assigns at most `m - 1` colors to every vertex `v ∈ V`. -/
theorem localLPRound_card_le (H : EdgeColoredHypergraph V E C) {b m : ℕ}
    (sol : LocalLPSolution H b) {ρ : ℝ} (hb : 1 ≤ b) (hρ0 : 0 < ρ)
    (hm : (m : ℝ) = (b : ℝ) / ρ) {v : V} (hv : v ∈ H.verts) :
    (localLPRound H sol ρ v).card ≤ m - 1 := by
  classical
  set S := localLPRound H sol ρ v
  have hSsub : S ⊆ H.colors :=
    (H.isColorAssignment_iff _).1 (localLPRound_isColorAssignment H sol ρ) v hv
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hm_pos : 0 < m := by
    have : (0 : ℝ) < (m : ℝ) := hm ▸ div_pos hb_pos hρ0
    exact_mod_cast this
  by_contra hgt
  have hm_le : m ≤ S.card := by omega
  have hSne : S.Nonempty := Finset.card_pos.1 (lt_of_lt_of_le hm_pos hm_le)
  have hsum_lt := sum_lt_card_sub_mul_of_lt_threshold hSsub hSne
    (fun c hc ↦ by unfold S localLPRound at hc; exact (Finset.mem_filter.1 hc).2)
    (fun c hc ↦ sol.xv_le_one v hv c hc)
  have hρm : ρ * (m : ℝ) = (b : ℝ) := by
    rw [hm]
    field_simp [hρ0.ne']
  have hρS : (b : ℝ) ≤ ρ * (S.card : ℝ) := by
    rw [← hρm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 hm_le) hρ0.le
  have hbud := sol.budget_ge v hv
  linarith

/-- Objective bound of `localLPRound` against any feasible Local ECC LP solution. -/
theorem localLPRound_mistakeCount_le_lp (H : EdgeColoredHypergraph V E C) {b : ℕ}
    (sol : LocalLPSolution H b) {ρ : ℝ} (hρ1 : ρ < 1) :
    (H.mistakeCount (localLPRound H sol ρ) : ℝ) ≤ (1 / (1 - ρ)) * sol.obj := by
  classical
  have hpos : 0 < 1 - ρ := by linarith
  rw [H.mistakeCount_eq_sum, Nat.cast_sum, LocalLPSolution.obj, Finset.mul_sum]
  refine Finset.sum_le_sum fun e he ↦ ?_
  split_ifs with hmis
  · obtain ⟨v, hv, hnot⟩ := (H.isMistake_iff _ e).1 hmis
    have hge : 1 - ρ ≤ sol.xv v (H.color e) := by
      by_contra hlt
      push Not at hlt
      apply hnot
      unfold localLPRound
      exact Finset.mem_filter.2 ⟨H.color_mem he, hlt⟩
    have hxe : 1 - ρ ≤ sol.xe e := hge.trans (sol.edge_ge e he v hv)
    have h1 : (1 : ℝ) ≤ (1 / (1 - ρ)) * (1 - ρ) := by field_simp [hpos.ne']; rfl
    calc ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
      _ ≤ (1 / (1 - ρ)) * (1 - ρ) := h1
      _ ≤ (1 / (1 - ρ)) * sol.xe e := mul_le_mul_of_nonneg_left hxe (by positivity)
  · simp only [Nat.cast_zero]
    exact mul_nonneg (by positivity) (sol.xe_nonneg e he)

/-- **Theorem 4.2 (`thm:LLP`)**: rounding an optimal Local ECC LP solution at threshold
`ρ ∈ (0, 1)` with `b / ρ = m ∈ ℕ` gives a bicriteria `(1 / (1 - ρ), 1 / ρ - 1 / b)`-approximation
for Local ECC. -/
theorem localLP_bicriteria_approx (H : EdgeColoredHypergraph V E C) {b m : ℕ}
    {sol : LocalLPSolution H b} (hopt : IsOptimalLocalLP sol) {ρ : ℝ}
    (hb : 1 ≤ b) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hm : (m : ℝ) = (b : ℝ) / ρ) :
    H.IsLocalColoring (m - 1) (localLPRound H sol ρ) ∧
      ((m - 1 : ℕ) : ℝ) = (b : ℝ) * (1 / ρ - 1 / (b : ℝ)) ∧
      (H.mistakeCount (localLPRound H sol ρ) : ℝ) ≤
        (1 / (1 - ρ)) * (H.optLocalMistakes b : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have h1ρ : 0 < 1 - ρ := by linarith
  have hm_ge : 1 ≤ m := by
    have : (1 : ℝ) < (m : ℝ) := by
      rw [hm]
      exact (one_lt_div hρ0).2 (lt_of_lt_of_le hρ1 (by exact_mod_cast hb))
    exact_mod_cast this.le
  refine ⟨(H.isLocalColoring_iff (m - 1) _).2 ⟨localLPRound_isColorAssignment H sol ρ,
      fun v hv ↦ localLPRound_card_le H sol hb hρ0 hm hv⟩, ?_, ?_⟩
  · rw [Nat.cast_sub hm_ge, Nat.cast_one, hm]
    field_simp [hρ0.ne', hb_pos.ne']
  · exact (localLPRound_mistakeCount_le_lp H sol hρ1).trans
      (mul_le_mul_of_nonneg_left hopt.obj_le_opt (by positivity))

/-- Corollary of Theorem `thm:LLP` (line 538): setting `ρ = b / (b + 1)` yields a single-criteria
`(b + 1)`-approximation for Local ECC with no budget violation. -/
theorem localLP_single_criteria_approx (H : EdgeColoredHypergraph V E C) {b : ℕ}
    {sol : LocalLPSolution H b} (hopt : IsOptimalLocalLP sol) (hb : 1 ≤ b) :
    let ρ : ℝ := (b : ℝ) / ((b : ℝ) + 1)
    H.IsLocalColoring b (localLPRound H sol ρ) ∧
      (H.mistakeCount (localLPRound H sol ρ) : ℝ) ≤
        ((b : ℝ) + 1) * (H.optLocalMistakes b : ℝ) := by
  intro ρ
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hρ0 : 0 < ρ := by dsimp only [ρ]; positivity
  have hρ1 : ρ < 1 := by dsimp only [ρ]; rw [div_lt_one (by linarith)]; linarith
  have hm : ((b + 1 : ℕ) : ℝ) = (b : ℝ) / ρ := by
    dsimp only [ρ]
    push_cast
    field_simp [hb_pos.ne']
  obtain ⟨hloc, -, hmis⟩ := localLP_bicriteria_approx H hopt hb hρ0 hρ1 hm
  have hfac : 1 / (1 - ρ) = (b : ℝ) + 1 := by
    dsimp only [ρ]
    field_simp [hb_pos.ne']
    ring
  rw [Nat.add_sub_cancel] at hloc
  rw [hfac] at hmis
  exact ⟨hloc, hmis⟩

/-- Corollary of Theorem `thm:LLP` (line 538): setting `ρ = 1 / 2` yields a bicriteria
`(2, 2 - 1 / b)`-approximation for Local ECC. -/
theorem localLP_half_approx (H : EdgeColoredHypergraph V E C) {b : ℕ}
    {sol : LocalLPSolution H b} (hopt : IsOptimalLocalLP sol) (hb : 1 ≤ b) :
    H.IsLocalColoring (2 * b - 1) (localLPRound H sol (1 / 2)) ∧
      ((2 * b - 1 : ℕ) : ℝ) = (b : ℝ) * (2 - 1 / (b : ℝ)) ∧
      (H.mistakeCount (localLPRound H sol (1 / 2)) : ℝ) ≤
        2 * (H.optLocalMistakes b : ℝ) := by
  have hm : ((2 * b : ℕ) : ℝ) = (b : ℝ) / (1 / 2 : ℝ) := by push_cast; ring
  obtain ⟨hloc, hbud, hmis⟩ :=
    localLP_bicriteria_approx H hopt hb (by norm_num) (by norm_num) hm
  refine ⟨hloc, ?_, ?_⟩
  · simpa only [one_div_one_div] using hbud
  · norm_num at hmis
    exact hmis

end LocalLP

/-! ### Threshold rounding operator (Eqs. (7)–(10)) -/

section ThresholdRounding

/-- The threshold rounding operator `⌊x⌉_δ` for `x ≥ 0` and `δ ∈ (0, 1)` (Eq. (7)): rounds down to
`⌊x⌋` if `x - ⌊x⌋ < δ`, and up to `⌈x⌉` otherwise. -/
noncomputable def thresholdRound (δ x : ℝ) : ℕ :=
  if x - (⌊x⌋₊ : ℝ) < δ then ⌊x⌋₊ else ⌈x⌉₊

/-- Eq. (8): `⌊x⌉_δ + δ ≥ x` for all `x ≥ 0` and `δ > 0`. -/
theorem le_thresholdRound_add {δ x : ℝ} (hδ0 : 0 < δ) :
    x ≤ (thresholdRound δ x : ℝ) + δ := by
  unfold thresholdRound
  split_ifs with h
  · linarith
  · have hceil : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
    linarith

/-- Eq. (9): `⌊x⌉_δ ≤ x + (1 - δ)` for all `x ≥ 0` and `δ < 1`. -/
theorem thresholdRound_le_add {δ x : ℝ} (hx : 0 ≤ x) (hδ1 : δ < 1) :
    (thresholdRound δ x : ℝ) ≤ x + (1 - δ) := by
  unfold thresholdRound
  split_ifs with h
  · have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
    linarith
  · push Not at h
    have hlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have hceil_le : ⌈x⌉₊ ≤ ⌊x⌋₊ + 1 := Nat.ceil_le.2 (by exact_mod_cast hlt.le)
    have hceilR : (⌈x⌉₊ : ℝ) ≤ (⌊x⌋₊ : ℝ) + 1 := by exact_mod_cast hceil_le
    linarith

/-- Eq. (10): `⌊x⌉_δ ≤ (1 / δ) · x` for all `x ≥ 0` and `δ ∈ (0, 1)`. -/
theorem thresholdRound_le_div {δ x : ℝ} (hx : 0 ≤ x) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (thresholdRound δ x : ℝ) ≤ (1 / δ) * x := by
  unfold thresholdRound
  split_ifs with h
  · have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
    have h1 : (1 : ℝ) ≤ 1 / δ := (one_le_div hδ0).2 hδ1.le
    calc (⌊x⌋₊ : ℝ) ≤ x := hfl
      _ = 1 * x := (one_mul x).symm
      _ ≤ (1 / δ) * x := mul_le_mul_of_nonneg_right h1 hx
  · push Not at h
    have hlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have hceil_le : ⌈x⌉₊ ≤ ⌊x⌋₊ + 1 := Nat.ceil_le.2 (by exact_mod_cast hlt.le)
    have hceilR : (⌈x⌉₊ : ℝ) ≤ (⌊x⌋₊ : ℝ) + 1 := by exact_mod_cast hceil_le
    have hfl_nonneg : (0 : ℝ) ≤ (⌊x⌋₊ : ℝ) := Nat.cast_nonneg _
    have hmul : δ * ((⌊x⌋₊ : ℝ) + 1) ≤ x := by nlinarith
    have hmul' : δ * (⌈x⌉₊ : ℝ) ≤ x := (mul_le_mul_of_nonneg_left hceilR hδ0.le).trans hmul
    have hdiv : (⌈x⌉₊ : ℝ) ≤ x / δ := (le_div_iff₀ hδ0).2 (by linarith)
    simpa only [one_div_mul_eq_div] using hdiv

end ThresholdRounding

/-! ### Global ECC LP relaxation and Theorem 4.3 (`thm:GLP`) -/

section GlobalLP

variable {V E C : Type*}

/-- A feasible solution to the Global ECC linear programming relaxation Eq. (6). -/
structure GlobalLPSolution (H : EdgeColoredHypergraph V E C) (b : ℕ) where
  /-- Node-color distance variable `x_v^c ∈ [0, 1]`. -/
  xv : V → C → ℝ
  /-- Edge mistake variable `x_e ∈ [0, 1]`. -/
  xe : E → ℝ
  /-- Fractional extra color budget `y_v ≥ 0` allocated to node `v`. -/
  yv : V → ℝ
  /-- Nonnegativity of `x_v^c`. -/
  xv_nonneg : ∀ v ∈ H.verts, ∀ c ∈ H.colors, 0 ≤ xv v c
  /-- Upper bound `x_v^c ≤ 1`. -/
  xv_le_one : ∀ v ∈ H.verts, ∀ c ∈ H.colors, xv v c ≤ 1
  /-- Nonnegativity of `x_e`. -/
  xe_nonneg : ∀ e ∈ H.edges, 0 ≤ xe e
  /-- Upper bound `x_e ≤ 1`. -/
  xe_le_one : ∀ e ∈ H.edges, xe e ≤ 1
  /-- Nonnegativity of `y_v`. -/
  yv_nonneg : ∀ v ∈ H.verts, 0 ≤ yv v
  /-- Per-node color budget constraint `∑_{c ∈ [k]} x_v^c ≥ k - y_v - 1`. -/
  node_budget_ge : ∀ v ∈ H.verts, (H.colors.card : ℝ) - yv v - 1 ≤ ∑ c ∈ H.colors, xv v c
  /-- Global budget constraint `∑_{v ∈ V} y_v ≤ b`. -/
  global_budget_le : ∑ v ∈ H.verts, yv v ≤ (b : ℝ)
  /-- Edge consistency constraint `x_v^{ℓ(e)} ≤ x_e` for all `v ∈ e`. -/
  edge_ge : ∀ e ∈ H.edges, ∀ v ∈ H.inc e, xv v (H.color e) ≤ xe e

/-- The objective value `∑_{e ∈ E} x_e` of a Global ECC LP solution. -/
def GlobalLPSolution.obj {H : EdgeColoredHypergraph V E C} {b : ℕ}
    (sol : GlobalLPSolution H b) : ℝ :=
  ∑ e ∈ H.edges, sol.xe e

/-- A Global ECC LP solution is optimal if its objective is at most that of every feasible
solution. -/
def IsOptimalGlobalLP {H : EdgeColoredHypergraph V E C} {b : ℕ}
    (sol : GlobalLPSolution H b) : Prop :=
  ∀ sol' : GlobalLPSolution H b, sol.obj ≤ sol'.obj

/-- Integral relaxation embedding: every feasible Global ECC coloring induces a feasible LP
solution with objective `H.mistakeCount lam`. -/
noncomputable def globalLPSolutionOfColoring {H : EdgeColoredHypergraph V E C} {b : ℕ}
    {lam : V → Finset C} (hlam : H.IsGlobalColoring b lam) : GlobalLPSolution H b where
  xv v c := @ite ℝ (c ∈ lam v) (Classical.dec _) 0 1
  xe e := @ite ℝ (H.IsMistake lam e) (Classical.dec _) 1 0
  yv v := (((lam v).card - 1 : ℕ) : ℝ)
  xv_nonneg _ _ _ _ := by classical split_ifs <;> norm_num
  xv_le_one _ _ _ _ := by classical split_ifs <;> norm_num
  xe_nonneg _ _ := by classical split_ifs <;> norm_num
  xe_le_one _ _ := by classical split_ifs <;> norm_num
  yv_nonneg _ _ := Nat.cast_nonneg _
  node_budget_ge v hv := by
    obtain ⟨hca, hge1, -⟩ := (H.isGlobalColoring_iff b lam).1 hlam
    rw [sum_notMem_indicator (lam v) H.colors ((H.isColorAssignment_iff lam).1 hca v hv)]
    have hsubR : (((lam v).card - 1 : ℕ) : ℝ) = ((lam v).card : ℝ) - 1 := by
      rw [Nat.cast_sub (hge1 v hv), Nat.cast_one]
    rw [hsubR]
    linarith
  global_budget_le := by
    obtain ⟨-, -, hbud⟩ := (H.isGlobalColoring_iff b lam).1 hlam
    rw [← Nat.cast_sum]
    exact Nat.cast_le.2 hbud
  edge_ge e _ v hv := by
    classical
    by_cases hc : H.color e ∈ lam v
    · simp only [hc, ↓reduceIte]
      split_ifs <;> norm_num
    · have hmis : H.IsMistake lam e := (H.isMistake_iff lam e).2 ⟨v, hv, hc⟩
      simp only [hc, hmis, ↓reduceIte, le_refl]

/-- The objective of `globalLPSolutionOfColoring` equals `H.mistakeCount lam`. -/
theorem globalLPSolutionOfColoring_obj {H : EdgeColoredHypergraph V E C} {b : ℕ}
    {lam : V → Finset C} (hlam : H.IsGlobalColoring b lam) :
    (globalLPSolutionOfColoring hlam).obj = (H.mistakeCount lam : ℝ) := by
  classical
  rw [GlobalLPSolution.obj, H.mistakeCount_eq_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  unfold globalLPSolutionOfColoring
  dsimp only
  by_cases h : H.IsMistake lam e <;> simp [h]

/-- Every optimal Global ECC LP solution lower-bounds `optGlobalMistakes H b`. -/
theorem IsOptimalGlobalLP.obj_le_opt {H : EdgeColoredHypergraph V E C} {b : ℕ}
    {sol : GlobalLPSolution H b} (hopt : IsOptimalGlobalLP sol) (hc : H.colors.Nonempty) :
    sol.obj ≤ (H.optGlobalMistakes b : ℝ) := by
  obtain ⟨lam, hlam, heq⟩ := H.exists_isGlobalColoring_opt b hc
  calc sol.obj ≤ (globalLPSolutionOfColoring hlam).obj := hopt _
    _ = (H.mistakeCount lam : ℝ) := globalLPSolutionOfColoring_obj hlam
    _ = (H.optGlobalMistakes b : ℝ) := by rw [heq]

/-- Per-node threshold `ρ_v = (1 - δ) / (⌊y_v⌉_δ + 2)` for Theorem `thm:GLP`. -/
noncomputable def globalLPThreshold (δ : ℝ) (yv : V → ℝ) (v : V) : ℝ :=
  (1 - δ) / ((thresholdRound δ (yv v) : ℝ) + 2)

/-- Literal LP rounding for Global ECC (Theorem `thm:GLP`): assign color `c` to node `v` iff
`x_v^c < ρ_v`. -/
noncomputable def globalLPRound (H : EdgeColoredHypergraph V E C) {b : ℕ}
    (sol : GlobalLPSolution H b) (δ : ℝ) (v : V) : Finset C := by
  classical
  exact H.colors.filter fun c ↦ sol.xv v c < globalLPThreshold δ sol.yv v

/-- Strictly feasible completion of `globalLPRound`: assigns an arbitrary palette color to any node
that received zero colors from `globalLPRound`, ensuring `1 ≤ |λ(v)|` without increasing mistakes
or extra budget. -/
noncomputable def globalLPRoundPadded (H : EdgeColoredHypergraph V E C) {b : ℕ}
    (sol : GlobalLPSolution H b) (δ : ℝ) (hc : H.colors.Nonempty) (v : V) : Finset C := by
  classical
  exact if (globalLPRound H sol δ v).Nonempty then globalLPRound H sol δ v else {hc.choose}

/-- Per-node cardinality bound in Theorem `thm:GLP`: `|λ(v)| ≤ ⌊y_v⌉_δ + 1`. -/
theorem globalLPRound_card_le (H : EdgeColoredHypergraph V E C) {b : ℕ}
    (sol : GlobalLPSolution H b) {δ : ℝ} (hδ0 : 0 < δ)
    {v : V} (hv : v ∈ H.verts) :
    (globalLPRound H sol δ v).card ≤ thresholdRound δ (sol.yv v) + 1 := by
  classical
  set S := globalLPRound H sol δ v
  set r := thresholdRound δ (sol.yv v)
  set ρv := globalLPThreshold δ sol.yv v
  have hSsub : S ⊆ H.colors := fun c hc ↦ (Finset.mem_filter.1 hc).1
  have hden_pos : (0 : ℝ) < (r : ℝ) + 2 := by positivity
  have hρv_lt_one : ρv < 1 := by
    dsimp only [ρv, globalLPThreshold]
    rw [div_lt_one hden_pos]
    linarith [Nat.cast_nonneg (α := ℝ) r]
  by_contra hgt
  have hm_le : r + 2 ≤ S.card := by omega
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  have hsum_lt := sum_lt_card_sub_mul_of_lt_threshold hSsub hSne
    (fun c hc ↦ (Finset.mem_filter.1 hc).2) (fun c hc ↦ sol.xv_le_one v hv c hc)
  have hprod : ((r : ℝ) + 2) * ρv = 1 - δ := by
    dsimp only [ρv, globalLPThreshold]
    field_simp [hden_pos.ne']
    ring
  have hle_S : ((r : ℝ) + 2) * (1 - ρv) ≤ (S.card : ℝ) * (1 - ρv) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hm_le) (by linarith)
  have hprop1 : sol.yv v ≤ (r : ℝ) + δ := le_thresholdRound_add hδ0
  have hbud := sol.node_budget_ge v hv
  linarith

/-- Extra budget bound in Theorem `thm:GLP`: `∑_v (|λ(v)| - 1) ≤ (1 / δ) · b`. -/
theorem globalLPRound_extra_budget_le (H : EdgeColoredHypergraph V E C) {b : ℕ}
    (sol : GlobalLPSolution H b) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ((∑ v ∈ H.verts, ((globalLPRound H sol δ v).card - 1) : ℕ) : ℝ) ≤ (1 / δ) * (b : ℝ) := by
  have hnat : ∑ v ∈ H.verts, ((globalLPRound H sol δ v).card - 1) ≤
      ∑ v ∈ H.verts, thresholdRound δ (sol.yv v) := by
    refine Finset.sum_le_sum fun v hv ↦ ?_
    have hcard := globalLPRound_card_le H sol hδ0 hv
    omega
  calc ((∑ v ∈ H.verts, ((globalLPRound H sol δ v).card - 1) : ℕ) : ℝ)
      ≤ ((∑ v ∈ H.verts, thresholdRound δ (sol.yv v) : ℕ) : ℝ) := Nat.cast_le.2 hnat
    _ = ∑ v ∈ H.verts, (thresholdRound δ (sol.yv v) : ℝ) := Nat.cast_sum _ _
    _ ≤ ∑ v ∈ H.verts, (1 / δ) * sol.yv v := Finset.sum_le_sum fun v hv ↦
          thresholdRound_le_div (sol.yv_nonneg v hv) hδ0 hδ1
    _ = (1 / δ) * ∑ v ∈ H.verts, sol.yv v := (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / δ) * (b : ℝ) := mul_le_mul_of_nonneg_left sol.global_budget_le (by positivity)

/-- Objective bound of `globalLPRound` against any feasible Global ECC LP solution. -/
theorem globalLPRound_mistakeCount_le_lp (H : EdgeColoredHypergraph V E C) {b : ℕ}
    (sol : GlobalLPSolution H b) {δ : ℝ} (hδ1 : δ < 1) :
    (H.mistakeCount (globalLPRound H sol δ) : ℝ) ≤
      (((b : ℝ) + 2) / (1 - δ) + 1) * sol.obj := by
  classical
  have h1δ : 0 < 1 - δ := by linarith
  have hfac_nonneg : 0 ≤ ((b : ℝ) + 2) / (1 - δ) + 1 := by positivity
  rw [H.mistakeCount_eq_sum, Nat.cast_sum, GlobalLPSolution.obj, Finset.mul_sum]
  refine Finset.sum_le_sum fun e he ↦ ?_
  split_ifs with hmis
  · obtain ⟨v, hv, hnot⟩ := (H.isMistake_iff _ e).1 hmis
    have hvV : v ∈ H.verts := H.inc_subset_verts he hv
    have hge : globalLPThreshold δ sol.yv v ≤ sol.xv v (H.color e) := by
      by_contra hlt
      push Not at hlt
      apply hnot
      unfold globalLPRound
      exact Finset.mem_filter.2 ⟨H.color_mem he, hlt⟩
    have hxe : globalLPThreshold δ sol.yv v ≤ sol.xe e := hge.trans (sol.edge_ge e he v hv)
    have hyv_le : sol.yv v ≤ (b : ℝ) :=
      (Finset.single_le_sum (f := sol.yv) (fun u hu ↦ sol.yv_nonneg u hu) hvV).trans
        sol.global_budget_le
    have hprop2 : (thresholdRound δ (sol.yv v) : ℝ) ≤ sol.yv v + (1 - δ) :=
      thresholdRound_le_add (sol.yv_nonneg v hvV) hδ1
    have hρ_pos : 0 < globalLPThreshold δ sol.yv v := by
      unfold globalLPThreshold
      positivity
    have hinv : 1 / globalLPThreshold δ sol.yv v ≤ ((b : ℝ) + 2) / (1 - δ) + 1 := by
      unfold globalLPThreshold
      rw [one_div_div]
      calc ((thresholdRound δ (sol.yv v) : ℝ) + 2) / (1 - δ)
          ≤ (sol.yv v + (1 - δ) + 2) / (1 - δ) := by gcongr
        _ = (sol.yv v + 2) / (1 - δ) + 1 := by field_simp [h1δ.ne']; ring
        _ ≤ ((b : ℝ) + 2) / (1 - δ) + 1 := by gcongr
    have h1 : (1 : ℝ) ≤ (1 / globalLPThreshold δ sol.yv v) * sol.xe e := by
      calc (1 : ℝ) = (1 / globalLPThreshold δ sol.yv v) * globalLPThreshold δ sol.yv v := by
            field_simp [hρ_pos.ne']
        _ ≤ (1 / globalLPThreshold δ sol.yv v) * sol.xe e :=
            mul_le_mul_of_nonneg_left hxe (by positivity)
    calc ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
      _ ≤ (1 / globalLPThreshold δ sol.yv v) * sol.xe e := h1
      _ ≤ (((b : ℝ) + 2) / (1 - δ) + 1) * sol.xe e :=
          mul_le_mul_of_nonneg_right hinv (sol.xe_nonneg e he)
  · simp only [Nat.cast_zero]
    exact mul_nonneg hfac_nonneg (sol.xe_nonneg e he)

/-- **Theorem 4.3 (`thm:GLP`)**: rounding an optimal Global ECC LP solution with threshold
`δ ∈ (0, 1)` produces a bicriteria `((b + 2) / (1 - δ) + 1, 1 / δ)`-approximation for
Global ECC. -/
theorem globalLP_bicriteria_approx (H : EdgeColoredHypergraph V E C) {b : ℕ}
    {sol : GlobalLPSolution H b} (hopt : IsOptimalGlobalLP sol) (hc : H.colors.Nonempty)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    H.IsColorAssignment (globalLPRound H sol δ) ∧
      ((∑ v ∈ H.verts, ((globalLPRound H sol δ v).card - 1) : ℕ) : ℝ) ≤ (1 / δ) * (b : ℝ) ∧
      (H.mistakeCount (globalLPRound H sol δ) : ℝ) ≤
        (((b : ℝ) + 2) / (1 - δ) + 1) * (H.optGlobalMistakes b : ℝ) := by
  have h1δ : 0 < 1 - δ := by linarith
  refine ⟨(H.isColorAssignment_iff _).2 fun v _ c hcmem ↦ by
      classical
      unfold globalLPRound at hcmem
      exact (Finset.mem_filter.1 hcmem).1,
    globalLPRound_extra_budget_le H sol hδ0 hδ1,
    (globalLPRound_mistakeCount_le_lp H sol hδ1).trans
      (mul_le_mul_of_nonneg_left (hopt.obj_le_opt hc) (by positivity))⟩

/-- Strictly feasible padded version of Theorem `thm:GLP`: assigning one arbitrary color to any
empty-colored node yields a genuine `IsGlobalColoring ⌊(1 / δ) * b⌋₊` solution with the exact
same bicriteria guarantees. -/
theorem globalLP_bicriteria_approx_padded (H : EdgeColoredHypergraph V E C) {b : ℕ}
    {sol : GlobalLPSolution H b} (hopt : IsOptimalGlobalLP sol) (hc : H.colors.Nonempty)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    H.IsGlobalColoring ⌊(1 / δ) * (b : ℝ)⌋₊ (globalLPRoundPadded H sol δ hc) ∧
      (H.mistakeCount (globalLPRoundPadded H sol δ hc) : ℝ) ≤
        (((b : ℝ) + 2) / (1 - δ) + 1) * (H.optGlobalMistakes b : ℝ) := by
  classical
  obtain ⟨hca, hbud, hmis⟩ := globalLP_bicriteria_approx H hopt hc hδ0 hδ1
  have hca' := (H.isColorAssignment_iff _).1 hca
  have hsub : ∀ v ∈ H.verts, globalLPRound H sol δ v ⊆ globalLPRoundPadded H sol δ hc v := by
    intro v _
    unfold globalLPRoundPadded
    split_ifs with hne
    · exact Finset.Subset.rfl
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
      exact Finset.empty_subset _
  have hcard_eq : ∀ v ∈ H.verts,
      (globalLPRoundPadded H sol δ hc v).card - 1 = (globalLPRound H sol δ v).card - 1 := by
    intro v _
    unfold globalLPRoundPadded
    split_ifs with hne
    · rfl
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
      simp
  refine ⟨(H.isGlobalColoring_iff _ _).2 ⟨(H.isColorAssignment_iff _).2 ?_, ?_, ?_⟩, ?_⟩
  · intro v hv
    unfold globalLPRoundPadded
    split_ifs
    · exact hca' v hv
    · exact Finset.singleton_subset_iff.2 hc.choose_spec
  · intro v _
    unfold globalLPRoundPadded
    split_ifs with hne
    · exact Finset.one_le_card.2 hne
    · simp
  · rw [Finset.sum_congr rfl hcard_eq]
    exact Nat.le_floor hbud
  · exact (Nat.cast_le.2 (H.mistakeCount_anti hsub)).trans hmis

/-- Corollary of Theorem `thm:GLP` (line 597): setting `δ = 1 / 2` yields a bicriteria
`(2b + 5, 2)`-approximation for Global ECC. -/
theorem globalLP_half_approx (H : EdgeColoredHypergraph V E C) {b : ℕ}
    {sol : GlobalLPSolution H b} (hopt : IsOptimalGlobalLP sol) (hc : H.colors.Nonempty) :
    H.IsGlobalColoring (2 * b) (globalLPRoundPadded H sol (1 / 2) hc) ∧
      (H.mistakeCount (globalLPRoundPadded H sol (1 / 2) hc) : ℝ) ≤
        (2 * (b : ℝ) + 5) * (H.optGlobalMistakes b : ℝ) := by
  obtain ⟨hglob, hmis⟩ :=
    globalLP_bicriteria_approx_padded H hopt hc (δ := 1 / 2) (by norm_num) (by norm_num)
  have hfloor : ⌊(1 / (1 / 2 : ℝ)) * (b : ℝ)⌋₊ = 2 * b := by
    have : (1 / (1 / 2 : ℝ)) * (b : ℝ) = ((2 * b : ℕ) : ℝ) := by push_cast; ring
    rw [this, Nat.floor_natCast]
  have hfac : ((b : ℝ) + 2) / (1 - (1 / 2 : ℝ)) + 1 = 2 * (b : ℝ) + 5 := by ring
  rw [hfloor] at hglob
  rw [hfac] at hmis
  exact ⟨hglob, hmis⟩

end GlobalLP

/-! ### Robust ECC LP relaxation, Theorem 4.4 (`thm:RLP`), and integrality gap -/

section RobustLP

variable {V E C : Type*}

/-- A feasible solution to the Robust ECC linear programming relaxation Eq. (11). -/
structure RobustLPSolution (H : EdgeColoredHypergraph V E C) (b : ℕ) where
  /-- Node-color distance variable `x_v^c ∈ [0, 1]`. -/
  xv : V → C → ℝ
  /-- Edge mistake variable `x_e ∈ [0, 1]`. -/
  xe : E → ℝ
  /-- Fractional node deletion variable `z_v ∈ [0, 1]`. -/
  zv : V → ℝ
  /-- Nonnegativity of `x_v^c`. -/
  xv_nonneg : ∀ v ∈ H.verts, ∀ c ∈ H.colors, 0 ≤ xv v c
  /-- Upper bound `x_v^c ≤ 1`. -/
  xv_le_one : ∀ v ∈ H.verts, ∀ c ∈ H.colors, xv v c ≤ 1
  /-- Nonnegativity of `x_e`. -/
  xe_nonneg : ∀ e ∈ H.edges, 0 ≤ xe e
  /-- Upper bound `x_e ≤ 1`. -/
  xe_le_one : ∀ e ∈ H.edges, xe e ≤ 1
  /-- Nonnegativity of `z_v`. -/
  zv_nonneg : ∀ v ∈ H.verts, 0 ≤ zv v
  /-- Upper bound `z_v ≤ 1`. -/
  zv_le_one : ∀ v ∈ H.verts, zv v ≤ 1
  /-- Single-color constraint `∑_{c ∈ [k]} x_v^c ≥ k - 1`. -/
  node_budget_ge : ∀ v ∈ H.verts, (H.colors.card : ℝ) - 1 ≤ ∑ c ∈ H.colors, xv v c
  /-- Edge consistency constraint `x_v^{ℓ(e)} - z_v ≤ x_e` for all `v ∈ e`. -/
  edge_ge : ∀ e ∈ H.edges, ∀ v ∈ H.inc e, xv v (H.color e) - zv v ≤ xe e
  /-- Node-deletion budget constraint `∑_{v ∈ V} z_v ≤ b`. -/
  delete_budget_le : ∑ v ∈ H.verts, zv v ≤ (b : ℝ)

/-- The objective value `∑_{e ∈ E} x_e` of a Robust ECC LP solution. -/
def RobustLPSolution.obj {H : EdgeColoredHypergraph V E C} {b : ℕ}
    (sol : RobustLPSolution H b) : ℝ :=
  ∑ e ∈ H.edges, sol.xe e

/-- A Robust ECC LP solution is optimal if its objective is at most that of every feasible
solution. -/
def IsOptimalRobustLP {H : EdgeColoredHypergraph V E C} {b : ℕ}
    (sol : RobustLPSolution H b) : Prop :=
  ∀ sol' : RobustLPSolution H b, sol.obj ≤ sol'.obj

/-- Integral relaxation embedding: every feasible Robust ECC coloring induces a feasible LP
solution with objective `H.mistakeCount lam`. -/
noncomputable def robustLPSolutionOfColoring {H : EdgeColoredHypergraph V E C} {b : ℕ}
    {lam : V → Finset C} (hlam : H.IsRobustColoring b lam) : RobustLPSolution H b := by
  classical
  have hrob := (H.isRobustColoring_iff b lam).1 hlam
  let D := hrob.2.choose
  have hD := hrob.2.choose_spec
  exact
    { xv := fun v c ↦ if v ∈ D then 1 else @ite ℝ (c ∈ lam v) (Classical.dec _) 0 1
      xe := fun e ↦ @ite ℝ (H.IsMistake lam e) (Classical.dec _) 1 0
      zv := fun v ↦ if v ∈ D then 1 else 0
      xv_nonneg := fun _ _ _ _ ↦ by split_ifs <;> norm_num
      xv_le_one := fun _ _ _ _ ↦ by split_ifs <;> norm_num
      xe_nonneg := fun _ _ ↦ by split_ifs <;> norm_num
      xe_le_one := fun _ _ ↦ by split_ifs <;> norm_num
      zv_nonneg := fun _ _ ↦ by split_ifs <;> norm_num
      zv_le_one := fun _ _ ↦ by split_ifs <;> norm_num
      node_budget_ge := fun v hv ↦ by
        by_cases hvD : v ∈ D
        · simp only [hvD, ↓reduceIte, Finset.sum_const, nsmul_eq_mul, mul_one]
          linarith
        · simp only [hvD, ↓reduceIte]
          rw [sum_notMem_indicator (lam v) H.colors ((H.isColorAssignment_iff lam).1 hrob.1 v hv),
            hD.2.2.2 v hv hvD, Nat.cast_one]
      edge_ge := fun e _ v hv ↦ by
        by_cases hvD : v ∈ D
        · simp only [hvD, ↓reduceIte, sub_self]
          split_ifs <;> norm_num
        · simp only [hvD, ↓reduceIte, sub_zero]
          by_cases hc : H.color e ∈ lam v
          · simp only [hc, ↓reduceIte]
            split_ifs <;> norm_num
          · have hmis : H.IsMistake lam e := (H.isMistake_iff lam e).2 ⟨v, hv, hc⟩
            simp only [hc, hmis, ↓reduceIte, le_refl]
      delete_budget_le := by
        have hsum : ∑ v ∈ H.verts, (if v ∈ D then (1 : ℝ) else 0) = (D.card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hflt : H.verts.filter (fun v ↦ v ∈ D) = D := by
            ext v
            simp only [Finset.mem_filter]
            exact ⟨And.right, fun hv ↦ ⟨hD.1 hv, hv⟩⟩
          rw [hflt]
        rw [hsum]
        exact Nat.cast_le.2 hD.2.1 }

/-- The objective of `robustLPSolutionOfColoring` equals `H.mistakeCount lam`. -/
theorem robustLPSolutionOfColoring_obj {H : EdgeColoredHypergraph V E C} {b : ℕ}
    {lam : V → Finset C} (hlam : H.IsRobustColoring b lam) :
    (robustLPSolutionOfColoring hlam).obj = (H.mistakeCount lam : ℝ) := by
  classical
  rw [RobustLPSolution.obj, H.mistakeCount_eq_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  unfold robustLPSolutionOfColoring
  dsimp only
  by_cases h : H.IsMistake lam e <;> simp [h]

/-- Every optimal Robust ECC LP solution lower-bounds `optRobustMistakes H b`. -/
theorem IsOptimalRobustLP.obj_le_opt {H : EdgeColoredHypergraph V E C} {b : ℕ}
    {sol : RobustLPSolution H b} (hopt : IsOptimalRobustLP sol) (hc : H.colors.Nonempty) :
    sol.obj ≤ (H.optRobustMistakes b : ℝ) := by
  obtain ⟨lam, hlam, heq⟩ := H.exists_isRobustColoring_opt b hc
  calc sol.obj ≤ (robustLPSolutionOfColoring hlam).obj := hopt _
    _ = (H.mistakeCount lam : ℝ) := robustLPSolutionOfColoring_obj hlam
    _ = (H.optRobustMistakes b : ℝ) := by rw [heq]

/-- The set of vertices deleted by the Robust ECC LP rounding scheme (`z_v ≥ ε`). -/
noncomputable def robustLPDeleted (H : EdgeColoredHypergraph V E C) {b : ℕ}
    (sol : RobustLPSolution H b) (ε : ℝ) : Finset V := by
  classical
  exact H.verts.filter fun v ↦ ε ≤ sol.zv v

/-- Literal LP rounding for Robust ECC (Theorem `thm:RLP`): delete `v` (assign all colors) if
`z_v ≥ ε`, and otherwise assign color `c` iff `x_v^c < 1 / 2`. -/
noncomputable def robustLPRound (H : EdgeColoredHypergraph V E C) {b : ℕ}
    (sol : RobustLPSolution H b) (ε : ℝ) (v : V) : Finset C := by
  classical
  exact if ε ≤ sol.zv v then H.colors else H.colors.filter fun c ↦ sol.xv v c < 1 / 2

/-- Strictly feasible completion of `robustLPRound`: assigns an arbitrary palette color to any
undeleted node receiving zero colors, ensuring `|λ(v)| = 1` on undeleted nodes without increasing
mistakes or deletions. -/
noncomputable def robustLPRoundPadded (H : EdgeColoredHypergraph V E C) {b : ℕ}
    (sol : RobustLPSolution H b) (ε : ℝ) (hc : H.colors.Nonempty) (v : V) : Finset C := by
  classical
  exact if ε ≤ sol.zv v then H.colors
    else if (H.colors.filter fun c ↦ sol.xv v c < 1 / 2).Nonempty
      then H.colors.filter fun c ↦ sol.xv v c < 1 / 2
      else {hc.choose}

/-- Every undeleted node receives at most one color under `robustLPRound`. -/
theorem robustLPRound_card_le_one (H : EdgeColoredHypergraph V E C) {b : ℕ}
    (sol : RobustLPSolution H b) (ε : ℝ) {v : V} (hv : v ∈ H.verts) (hnot : ¬ ε ≤ sol.zv v) :
    (robustLPRound H sol ε v).card ≤ 1 := by
  classical
  set S := H.colors.filter fun c ↦ sol.xv v c < 1 / 2
  have heq : robustLPRound H sol ε v = S := by simp [robustLPRound, hnot, S]
  rw [heq]
  by_contra hgt
  have h2 : 2 ≤ S.card := by omega
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  have hSsub : S ⊆ H.colors := Finset.filter_subset _ _
  have hsum_lt := sum_lt_card_sub_mul_of_lt_threshold hSsub hSne
    (fun c hc ↦ (Finset.mem_filter.1 hc).2) (fun c hc ↦ sol.xv_le_one v hv c hc)
  have h2R : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast h2
  have hbud := sol.node_budget_ge v hv
  linarith

/-- Deleted-node budget bound in Theorem `thm:RLP`: `|D| ≤ (1 / ε) · b`. -/
theorem robustLPDeleted_card_le (H : EdgeColoredHypergraph V E C) {b : ℕ}
    (sol : RobustLPSolution H b) {ε : ℝ} (hε0 : 0 < ε) :
    ((robustLPDeleted H sol ε).card : ℝ) ≤ (1 / ε) * (b : ℝ) := by
  classical
  have hstep : ((robustLPDeleted H sol ε).card : ℝ) ≤
      ∑ v ∈ H.verts, (1 / ε) * sol.zv v := by
    unfold robustLPDeleted
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun v hv ↦ ?_
    split_ifs with hge
    · simp only [Nat.cast_one]
      have h1 : (1 : ℝ) ≤ (1 / ε) * ε := by field_simp [hε0.ne']; rfl
      exact h1.trans (mul_le_mul_of_nonneg_left hge (by positivity))
    · simp only [Nat.cast_zero]
      exact mul_nonneg (by positivity) (sol.zv_nonneg v hv)
  calc ((robustLPDeleted H sol ε).card : ℝ)
      ≤ ∑ v ∈ H.verts, (1 / ε) * sol.zv v := hstep
    _ = (1 / ε) * ∑ v ∈ H.verts, sol.zv v := (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / ε) * (b : ℝ) := mul_le_mul_of_nonneg_left sol.delete_budget_le (by positivity)

/-- Objective bound of `robustLPRound` against any feasible Robust ECC LP solution. -/
theorem robustLPRound_mistakeCount_le_lp (H : EdgeColoredHypergraph V E C) {b : ℕ}
    (sol : RobustLPSolution H b) {ε : ℝ} (hεhalf : ε < 1 / 2) :
    (H.mistakeCount (robustLPRound H sol ε) : ℝ) ≤ (2 / (1 - 2 * ε)) * sol.obj := by
  classical
  have hden : 0 < 1 - 2 * ε := by linarith
  have hfac_nonneg : 0 ≤ 2 / (1 - 2 * ε) := by positivity
  rw [H.mistakeCount_eq_sum, Nat.cast_sum, RobustLPSolution.obj, Finset.mul_sum]
  refine Finset.sum_le_sum fun e he ↦ ?_
  split_ifs with hmis
  · obtain ⟨v, hv, hnot⟩ := (H.isMistake_iff _ e).1 hmis
    have hz_lt : sol.zv v < ε := by
      by_contra hge
      push Not at hge
      apply hnot
      simp only [robustLPRound, hge, ↓reduceIte]
      exact H.color_mem he
    have hxv_ge : 1 / 2 ≤ sol.xv v (H.color e) := by
      by_contra hlt
      push Not at hlt
      apply hnot
      have hnotge : ¬ ε ≤ sol.zv v := not_le.2 hz_lt
      simp only [robustLPRound, hnotge, ↓reduceIte, Finset.mem_filter]
      exact ⟨H.color_mem he, hlt⟩
    have hxe : (1 - 2 * ε) / 2 < sol.xe e := by
      have := sol.edge_ge e he v hv
      linarith
    have h1 : (1 : ℝ) ≤ (2 / (1 - 2 * ε)) * ((1 - 2 * ε) / 2) := by
      field_simp [hden.ne']
      rfl
    calc ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
      _ ≤ (2 / (1 - 2 * ε)) * ((1 - 2 * ε) / 2) := h1
      _ ≤ (2 / (1 - 2 * ε)) * sol.xe e := mul_le_mul_of_nonneg_left hxe.le hfac_nonneg
  · simp only [Nat.cast_zero]
    exact mul_nonneg hfac_nonneg (sol.xe_nonneg e he)

/-- **Theorem 4.4 (`thm:RLP`)**: rounding an optimal Robust ECC LP solution with parameter
`ε ∈ (0, 1 / 2)` yields a bicriteria `(2 / (1 - 2ε), 1 / ε)`-approximation for Robust ECC. -/
theorem robustLP_bicriteria_approx (H : EdgeColoredHypergraph V E C) {b : ℕ}
    {sol : RobustLPSolution H b} (hopt : IsOptimalRobustLP sol) (hc : H.colors.Nonempty)
    {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) :
    H.IsColorAssignment (robustLPRound H sol ε) ∧
      (∀ v ∈ H.verts, v ∉ robustLPDeleted H sol ε → (robustLPRound H sol ε v).card ≤ 1) ∧
      ((robustLPDeleted H sol ε).card : ℝ) ≤ (1 / ε) * (b : ℝ) ∧
      (H.mistakeCount (robustLPRound H sol ε) : ℝ) ≤
        (2 / (1 - 2 * ε)) * (H.optRobustMistakes b : ℝ) := by
  classical
  have hden : 0 < 1 - 2 * ε := by linarith
  refine ⟨(H.isColorAssignment_iff _).2 fun v _ ↦ by
      unfold robustLPRound
      split_ifs
      · exact Finset.Subset.rfl
      · exact Finset.filter_subset _ _,
    fun v hv hvnot ↦ robustLPRound_card_le_one H sol ε hv fun hge ↦
      hvnot (Finset.mem_filter.2 ⟨hv, hge⟩),
    robustLPDeleted_card_le H sol hε0,
    (robustLPRound_mistakeCount_le_lp H sol hεhalf).trans
      (mul_le_mul_of_nonneg_left (hopt.obj_le_opt hc) (by positivity))⟩

/-- Strictly feasible padded version of Theorem `thm:RLP`: assigning one arbitrary color to any
undeleted node receiving zero colors yields a genuine `IsRobustColoring ⌊(1 / ε) * b⌋₊` solution
with the same bicriteria bounds. -/
theorem robustLP_bicriteria_approx_padded (H : EdgeColoredHypergraph V E C) {b : ℕ}
    {sol : RobustLPSolution H b} (hopt : IsOptimalRobustLP sol) (hc : H.colors.Nonempty)
    {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) :
    H.IsRobustColoring ⌊(1 / ε) * (b : ℝ)⌋₊ (robustLPRoundPadded H sol ε hc) ∧
      (H.mistakeCount (robustLPRoundPadded H sol ε hc) : ℝ) ≤
        (2 / (1 - 2 * ε)) * (H.optRobustMistakes b : ℝ) := by
  classical
  obtain ⟨-, hle1, hdel, hmis⟩ := robustLP_bicriteria_approx H hopt hc hε0 hεhalf
  have hsub : ∀ v ∈ H.verts, robustLPRound H sol ε v ⊆ robustLPRoundPadded H sol ε hc v := by
    intro v _
    unfold robustLPRound robustLPRoundPadded
    split_ifs with hge hne
    · exact Finset.Subset.rfl
    · exact Finset.Subset.rfl
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
      exact Finset.empty_subset _
  refine ⟨(H.isRobustColoring_iff _ _).2 ⟨(H.isColorAssignment_iff _).2 ?_,
      robustLPDeleted H sol ε, Finset.filter_subset _ _, Nat.le_floor hdel, ?_, ?_⟩,
    (Nat.cast_le.2 (H.mistakeCount_anti hsub)).trans hmis⟩
  · intro v _
    unfold robustLPRoundPadded
    split_ifs
    · exact Finset.Subset.rfl
    · exact Finset.filter_subset _ _
    · exact Finset.singleton_subset_iff.2 hc.choose_spec
  · intro v hv
    have hge := (Finset.mem_filter.1 hv).2
    simp only [robustLPRoundPadded, hge, ↓reduceIte]
  · intro v hv hvnot
    have hnotge : ¬ ε ≤ sol.zv v := fun hge ↦ hvnot (Finset.mem_filter.2 ⟨hv, hge⟩)
    have h1 := hle1 v hv hvnot
    simp only [robustLPRound, hnotge, ↓reduceIte] at h1
    simp only [robustLPRoundPadded, hnotge, ↓reduceIte]
    split_ifs with hne
    · have hpos := Finset.one_le_card.2 hne
      omega
    · simp

/-- Corollary of Theorem `thm:RLP` (line 631): setting `ε = 1 / 3` gives a `(6, 3)`-approximation
for Robust ECC. -/
theorem robustLP_one_third_approx (H : EdgeColoredHypergraph V E C) {b : ℕ}
    {sol : RobustLPSolution H b} (hopt : IsOptimalRobustLP sol) (hc : H.colors.Nonempty) :
    H.IsRobustColoring (3 * b) (robustLPRoundPadded H sol (1 / 3) hc) ∧
      (H.mistakeCount (robustLPRoundPadded H sol (1 / 3) hc) : ℝ) ≤
        6 * (H.optRobustMistakes b : ℝ) := by
  obtain ⟨hrob, hmis⟩ :=
    robustLP_bicriteria_approx_padded H hopt hc (ε := 1 / 3) (by norm_num) (by norm_num)
  have hfloor : ⌊(1 / (1 / 3 : ℝ)) * (b : ℝ)⌋₊ = 3 * b := by
    have : (1 / (1 / 3 : ℝ)) * (b : ℝ) = ((3 * b : ℕ) : ℝ) := by push_cast; ring
    rw [this, Nat.floor_natCast]
  have hfac : (2 : ℝ) / (1 - 2 * (1 / 3 : ℝ)) = 6 := by norm_num
  rw [hfloor] at hrob
  rw [hfac] at hmis
  exact ⟨hrob, hmis⟩

/-- Corollary of Theorem `thm:RLP` (line 631): setting `ε = 1 / 4` gives a `(4, 4)`-approximation
for Robust ECC. -/
theorem robustLP_one_fourth_approx (H : EdgeColoredHypergraph V E C) {b : ℕ}
    {sol : RobustLPSolution H b} (hopt : IsOptimalRobustLP sol) (hc : H.colors.Nonempty) :
    H.IsRobustColoring (4 * b) (robustLPRoundPadded H sol (1 / 4) hc) ∧
      (H.mistakeCount (robustLPRoundPadded H sol (1 / 4) hc) : ℝ) ≤
        4 * (H.optRobustMistakes b : ℝ) := by
  obtain ⟨hrob, hmis⟩ :=
    robustLP_bicriteria_approx_padded H hopt hc (ε := 1 / 4) (by norm_num) (by norm_num)
  have hfloor : ⌊(1 / (1 / 4 : ℝ)) * (b : ℝ)⌋₊ = 4 * b := by
    have : (1 / (1 / 4 : ℝ)) * (b : ℝ) = ((4 * b : ℕ) : ℝ) := by push_cast; ring
    rw [this, Nat.floor_natCast]
  have hfac : (2 : ℝ) / (1 - 2 * (1 / 4 : ℝ)) = 4 := by norm_num
  rw [hfloor] at hrob
  rw [hfac] at hmis
  exact ⟨hrob, hmis⟩

/-! ### Unbounded integrality gap for Robust ECC LP (Section 4.2, line 632) -/

/-- The 4-node, 2-hyperedge, 2-color instance demonstrating an unbounded integrality gap for the
Robust ECC LP relaxation at `b = 1` (Section 4.2, line 632): `e₁ = {v₁, v₂, v₃}` of color `0` and
`e₂ = {v₂, v₃, v₄}` of color `1`. -/
def robustGapHypergraph : EdgeColoredHypergraph (Fin 4) (Fin 2) (Fin 2) where
  toMultiHypergraph :=
    { verts := Finset.univ
      edges := Finset.univ
      inc := fun e ↦ if e = 0 then {0, 1, 2} else {1, 2, 3}
      inc_subset_verts := fun _ _ ↦ Finset.subset_univ _
      inc_eq_empty_of_notMem := fun _ h ↦ (h (Finset.mem_univ _)).elim }
  colors := Finset.univ
  color := id
  color_mem := fun _ _ ↦ Finset.mem_univ _

private theorem robustGapHypergraph_verts :
    robustGapHypergraph.verts = (Finset.univ : Finset (Fin 4)) := rfl

private theorem robustGapHypergraph_inc_zero :
    robustGapHypergraph.inc 0 = ({0, 1, 2} : Finset (Fin 4)) := rfl

private theorem robustGapHypergraph_inc_one :
    robustGapHypergraph.inc 1 = ({1, 2, 3} : Finset (Fin 4)) := rfl

/-- **Robust ECC LP integrality gap** (Section 4.2, line 632): on `robustGapHypergraph` with
`b = 1`, every feasible Robust ECC solution makes at least `1` mistake (`optRobustMistakes = 1`),
whereas the LP relaxation admits a feasible solution with objective `0`. -/
theorem robustLP_unbounded_integrality_gap :
    robustGapHypergraph.optRobustMistakes 1 = 1 ∧
      ∃ sol : RobustLPSolution robustGapHypergraph 1, sol.obj = 0 := by
  constructor
  · apply le_antisymm
    · -- Witness achieving 1 mistake: assign color 0 to all vertices (no deletions).
      let lam : Fin 4 → Finset (Fin 2) := fun _ ↦ {0}
      have hrob : robustGapHypergraph.IsRobustColoring 1 lam :=
        (robustGapHypergraph.isRobustColoring_iff 1 lam).2
          ⟨(robustGapHypergraph.isColorAssignment_iff lam).2 fun _ _ ↦ Finset.subset_univ _,
            ∅, Finset.empty_subset _, by decide,
            fun _ h ↦ (Finset.notMem_empty _ h).elim, fun _ _ _ ↦ by simp [lam]⟩
      have hmis : robustGapHypergraph.mistakeCount lam ≤ 1 := by
        rw [robustGapHypergraph.mistakeCount_eq_sum]
        have h0 : ¬ robustGapHypergraph.IsMistake lam 0 := by
          rw [robustGapHypergraph.isMistake_iff]
          push Not
          intro v _
          exact Finset.mem_singleton_self 0
        have hedg : robustGapHypergraph.edges = (Finset.univ : Finset (Fin 2)) := rfl
        rw [hedg, Fin.sum_univ_two]
        simp only [h0, ↓reduceIte, zero_add]
        split_ifs <;> omega
      exact (robustGapHypergraph.optRobustMistakes_le hrob).trans hmis
    · obtain ⟨lam, hrob, hopt⟩ :=
        robustGapHypergraph.exists_isRobustColoring_opt 1 ⟨0, Finset.mem_univ 0⟩
      rw [← hopt]
      by_contra hlt
      have h0 : robustGapHypergraph.mistakeCount lam = 0 := by omega
      have hsat : ∀ e ∈ robustGapHypergraph.edges, robustGapHypergraph.IsSatisfied lam e :=
        (robustGapHypergraph.mistakeCount_eq_zero_iff lam).1 h0
      have hsub_inc := (robustGapHypergraph.forall_isSatisfied_iff_incColors_subset lam).1 hsat
      obtain ⟨-, D, -, hDb, -, hDrem⟩ :=
        (robustGapHypergraph.isRobustColoring_iff 1 lam).1 hrob
      -- Both vertex 1 and vertex 2 have chromatic degree 2, so both must lie in D.
      have h12 : ({1, 2} : Finset (Fin 4)) ⊆ D := by
        intro v hv
        by_contra hvD
        have h1 : (lam v).card = 1 := hDrem v (Finset.mem_univ v) hvD
        have hcol : Finset.univ ⊆ robustGapHypergraph.incColors v := by
          intro c _
          fin_cases c
          · refine (robustGapHypergraph.mem_incColors_iff).2 ⟨0, Finset.mem_univ 0, ?_, rfl⟩
            rw [robustGapHypergraph_inc_zero]
            rcases Finset.mem_insert.1 hv with rfl | hv'
            · decide
            · rw [Finset.mem_singleton.1 hv']; decide
          · refine (robustGapHypergraph.mem_incColors_iff).2 ⟨1, Finset.mem_univ 1, ?_, rfl⟩
            rw [robustGapHypergraph_inc_one]
            rcases Finset.mem_insert.1 hv with rfl | hv'
            · decide
            · rw [Finset.mem_singleton.1 hv']; decide
        have h2 : 2 ≤ (lam v).card := by
          have := Finset.card_le_card (hcol.trans (hsub_inc v (Finset.mem_univ v)))
          simpa using this
        omega
      have hcard := (Finset.card_le_card h12).trans hDb
      have h2 : ({1, 2} : Finset (Fin 4)).card = 2 := by decide
      omega
  · -- Fractional LP solution with objective 0:
    -- v₀: x=(0,1), z=0; v₁, v₂: x=(1/2,1/2), z=1/2; v₃: x=(1,0), z=0; x_e = 0.
    refine ⟨{
      xv := fun v c ↦
        if v = 0 then (if c = 0 then 0 else 1)
        else if v = 3 then (if c = 0 then 1 else 0)
        else 1 / 2
      xe := fun _ ↦ 0
      zv := fun v ↦ if v = 1 ∨ v = 2 then 1 / 2 else 0
      xv_nonneg := fun v _ c _ ↦ by fin_cases v <;> fin_cases c <;> norm_num
      xv_le_one := fun v _ c _ ↦ by fin_cases v <;> fin_cases c <;> norm_num
      xe_nonneg := fun _ _ ↦ le_rfl
      xe_le_one := fun _ _ ↦ zero_le_one
      zv_nonneg := fun v _ ↦ by fin_cases v <;> norm_num
      zv_le_one := fun v _ ↦ by fin_cases v <;> norm_num
      node_budget_ge := fun v _ ↦ by
        fin_cases v <;> simp [robustGapHypergraph, Fin.sum_univ_two] <;> norm_num
      edge_ge := fun e _ v hv ↦ by
        fin_cases e
        · change v ∈ robustGapHypergraph.inc 0 at hv
          rw [robustGapHypergraph_inc_zero] at hv
          fin_cases v <;> simp [robustGapHypergraph] at hv ⊢
        · change v ∈ robustGapHypergraph.inc 1 at hv
          rw [robustGapHypergraph_inc_one] at hv
          fin_cases v <;> simp [robustGapHypergraph] at hv ⊢
      delete_budget_le := by
        rw [robustGapHypergraph_verts, Fin.sum_univ_four]
        norm_num
    }, ?_⟩
    simp [RobustLPSolution.obj]

end RobustLP

end Papers.arxiv_2305_17598
