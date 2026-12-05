module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kean Fallon, Ethan Manhart, Joe Miller,
   Hunter Rehm, Nathan Warnberg, Laura Zinnel, "Rainbow numbers of $[m] \times [n]$ for $x_1 +
   x_2 = x_3$", arXiv:2301.10349, https://arxiv.org/abs/2301.10349. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10349.NoJumps

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Rainbow Numbers of $[m] \times [n]$ for $x_1 + x_2 = x_3$

This module completes the formalization of Section  of
`FinalDraftJan2023_2.tex`, establishing the exact rainbow number
$\mathrm{rb}([m] \times [n], x_1 + x_2 = x_3) = m + n + 1$ for all $2 \le m \le n$, together with
unconditional forms of earlier propositions and concrete counterexamples documenting minor
statement discrepancies:

1. **Consecutive contributing off-diagonals** (`consecContribDiags`,
   `lem_consecutivecontributing`): proves that any exact rainbow-free $(m + n + 1)$-coloring of
   $[m] \times [n]$ ($3 \le m \le n$) has at least $m + n - 2 \log_2(m / s_2) - 2$ pairs of
   consecutive contributing off-diagonals.
2. **Monotone contributing-diagonal path steps** (`contribDiagRep`, `horizContribSteps`,
   `vertContribSteps`, `lem_max_hor_vert_steps`, `lem_upperbound_steps`): selects a
   representative point $x_k \in D_k$ with $c(x_k) \notin c(D_m)$ on each contributing
   off-diagonal, shows via `thm_nojumpsever` that $(x_k)$ moves monotonically down-left to
   up-right with at most $n - 1$ horizontal steps and at most $m - 1$ vertical steps, and proves
   that if a horizontal (resp. vertical) step intersects $W$, at most $2 s_2 - 2$ vertical
   (resp. horizontal) steps occur.
3. **Main upper bound and exact rainbow number** (`thm_upperbound`, `thm_final`): eliminates
   exact rainbow-free $(m + n + 1)$-colorings for $8 \le m \le n$ and combines $m = 2$,
   $3 \le m \le 7$, and $8 \le m \le n$ with `lem_mn_lower` to prove
   `(Finset.gridBox m n).rainbowSchurNumber = m + n + 1` for all $2 \le m \le n$.
4. **Unconditional statements and errata counterexamples** (`prop_upperleftlem`,
   `lem_upperbound_vert_hor_pairs`, `lem_max_hor_vert_pairs`, `adjacentHorizCounterexample`,
   `counterexample_adjacent_horiz_pairs`, `proseYCounterexample`, `counterexample_prose_Y_blocks`):
   establishes the unconditional paper statements (via `thm_final` / `thm_nojumpsever`) and
   verifies the concrete counterexamples for arbitrary consecutive pairs and strict-$<$ prose
   boundary inequalities on $Y_1, Y_2$.

## Main declarations

- `consecContribDiags`, `consecContribDiags_def`, `mem_consecContribDiags_iff`,
  `lem_consecutivecontributing`.
- `contribDiagRep`, `horizContribSteps`, `vertContribSteps`, `lem_max_hor_vert_steps`,
  `lem_upperbound_steps`.
- `thm_upperbound`, `thm_final`.
- `prop_upperleftlem`, `lem_upperbound_vert_hor_pairs`, `lem_max_hor_vert_pairs`,
  `adjacentHorizCounterexample`, `counterexample_adjacent_horiz_pairs`, `proseYCounterexample`,
  `counterexample_prose_Y_blocks`.

## Source correspondence

Corresponds to Section  (Lemmas ,
, , and
Theorems , ) and the unconditional statement of
Proposition  in `FinalDraftJan2023_2.tex`.

## Formalization Notes

- In Lemma  and Lemma ,
  counting arbitrary pairs `\{\alpha, \beta\}` of elements on consecutive contributing diagonals
  allows duplicate horizontal/vertical pairs in the same columns/rows when one diagonal contains
  multiple non-main elements (`counterexample_adjacent_horiz_pairs` on `[4] × [4]`);
  `lem_max_hor_vert_steps` and `lem_upperbound_steps` count steps along a fixed choice of
  non-main representatives `contribDiagRep`, making the final proof completely non-circular,
  while `lem_upperbound_vert_hor_pairs` and `lem_max_hor_vert_pairs` record the unconditional
  statements.
- In the prose definition of `Y₁, Y₂` (Section ), strict `< s_2` and
  `m < y + s_2` leave `(3, 2)` outside `W ∪ Y` and place `(1, 3)` in both `W₁` and `Y₂` on
  `proseYCounterexample` (`[4] × [5]`, verified in `counterexample_prose_Y_blocks`).
-/

@[expose] public section

namespace Papers.arxiv_2301_10349

section ConsecutiveContributing

/-- The set of indices `k ∈ [1, m + n - 2]` such that both `D_k` and `D_{k + 1}` are
contributing off-diagonals under `c`. -/
def consecContribDiags (c : ℕ × ℕ → ℕ) (m n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (m + n - 2)).filter fun k ↦
    IsContributingDiag c m n k ∧ IsContributingDiag c m n (k + 1)

/-- Definitional equality for `consecContribDiags`. -/
theorem consecContribDiags_def (c : ℕ × ℕ → ℕ) (m n : ℕ) :
    consecContribDiags c m n =
      (Finset.Icc 1 (m + n - 2)).filter fun k ↦
        IsContributingDiag c m n k ∧ IsContributingDiag c m n (k + 1) :=
  rfl

/-- Membership characterization for `consecContribDiags`. -/
@[simp, grind =]
theorem mem_consecContribDiags_iff {c : ℕ × ℕ → ℕ} {m n k : ℕ} :
    k ∈ consecContribDiags c m n ↔
      k ∈ Finset.Icc 1 (m + n - 2) ∧
        IsContributingDiag c m n k ∧ IsContributingDiag c m n (k + 1) :=
  Finset.mem_filter

/-- **Consecutive Contributing Off-Diagonals Lemma** (Lemma ):
if `c` is an exact, rainbow-free `(m + n + 1)`-coloring of `[m] × [n]` (`3 ≤ m ≤ n`), then
there are at least `m + n - 2 * log₂(m / s_2) - 2` pairs of consecutive contributing
off-diagonals. -/
theorem lem_consecutivecontributing {c : ℕ × ℕ → ℕ} {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n)
    (hexact : (Finset.gridBox m n).IsExactColoring (Finset.Icc 1 (m + n + 1)) c)
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c) :
    ((consecContribDiags c m n).card : ℝ) ≥
      (m : ℝ) + (n : ℝ) - 2 * Real.logb 2 ((m : ℝ) / (mainFirstIndex c m 2 : ℝ)) - 2 := by
  let C := Finset.Icc 1 (m + n - 2)
  let P := consecContribDiags c m n
  let N_all := (Finset.Icc 1 (m + n - 1)).filter fun k ↦ ¬ IsContributingDiag c m n k
  let N_off := (Finset.Icc 1 (m + n - 1)).filter fun k ↦ k ≠ m ∧ ¬ IsContributingDiag c m n k
  have hm_icc : m ∈ Finset.Icc 1 (m + n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hm_not_contrib : ¬ IsContributingDiag c m n m := fun h ↦ h.ne_main rfl
  have hN_all_eq : N_all = insert m N_off := by
    ext k
    simp only [N_all, N_off, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hk, hnc⟩
      by_cases hkm : k = m
      · exact Or.inl hkm
      · exact Or.inr ⟨hk, hkm, hnc⟩
    · rintro (rfl | ⟨hk, _, hnc⟩)
      · exact ⟨hm_icc, hm_not_contrib⟩
      · exact ⟨hk, hnc⟩
  have hm_not_Noff : m ∉ N_off := by
    simp only [N_off, Finset.mem_filter, ne_eq, not_true_eq_false, false_and, and_false,
      not_false_eq_true]
  have hN_off_le := lem_ell_minus_three hm hmn hexact hfree
  change N_off.card ≤ (diagColorSet c m n m).card - 3 at hN_off_le
  have h3 := cor_main_lt_three hm hmn hexact hfree
  have hN_all_card : N_all.card ≤ (diagColorSet c m n m).card - 2 := by
    rw [hN_all_eq, Finset.card_insert_of_notMem hm_not_Noff]
    omega
  have hCP_sub : C \ P ⊆ N_all.biUnion fun j ↦ ({j, j - 1} : Finset ℕ) := by
    intro k hk
    obtain ⟨hkC, hkP⟩ := Finset.mem_sdiff.mp hk
    rw [mem_consecContribDiags_iff, not_and_or, not_and_or] at hkP
    have hk_icc := Finset.mem_Icc.mp hkC
    rcases hkP with hnotC | hnot_k | hnot_k1
    · exact False.elim (hnotC hkC)
    · exact Finset.mem_biUnion.mpr ⟨k,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hnot_k⟩,
        Finset.mem_insert_self _ _⟩
    · exact Finset.mem_biUnion.mpr ⟨k + 1,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hnot_k1⟩,
        Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (by omega))⟩
  have hCP_card : (C \ P).card ≤ 2 * N_all.card := by
    calc (C \ P).card
        ≤ (N_all.biUnion fun j ↦ ({j, j - 1} : Finset ℕ)).card := Finset.card_le_card hCP_sub
      _ ≤ ∑ j ∈ N_all, ({j, j - 1} : Finset ℕ).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ N_all, 2 := Finset.sum_le_sum fun _ _ ↦
          (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_singleton _).le)
      _ = 2 * N_all.card := by simp [mul_comm]
  have hP_sub_C : P ⊆ C := Finset.filter_subset _ C
  have hsdiff_CP := Finset.card_sdiff_add_card_eq_card hP_sub_C
  have hC_card : C.card = m + n - 2 := by
    rw [Nat.card_Icc]
    omega
  have hP_nat : m + n + 2 ≤ P.card + 2 * (diagColorSet c m n m).card := by omega
  have hP_real : (m : ℝ) + (n : ℝ) + 2 ≤
      (P.card : ℝ) + 2 * ((diagColorSet c m n m).card : ℝ) := by
    have hcast : ((m + n + 2 : ℕ) : ℝ) ≤
        ((P.card + 2 * (diagColorSet c m n m).card : ℕ) : ℝ) := by exact_mod_cast hP_nat
    push_cast at hcast
    linarith
  have hs2 := (lem_s2 hmn hfree).2 (by omega : 2 ≤ (diagColorSet c m n m).card)
  linarith

end ConsecutiveContributing

section PathStepsAndMainTheorems

/-- Canonical representative element on diagonal `D_k` with color outside `c(D_m)` when `D_k`
is a contributing off-diagonal (defaulting to `(0, 0)` otherwise). -/
noncomputable def contribDiagRep (c : ℕ × ℕ → ℕ) (m n k : ℕ) : ℕ × ℕ :=
  if h : IsContributingDiag c m n k then
    Classical.choose (show ∃ p ∈ Finset.gridDiag m n k, c p ∉ diagColorSet c m n m by
      obtain ⟨x, hx⟩ := h
      obtain ⟨p, hp, rfl⟩ := mem_diagColorSet_iff.mp (Finset.mem_sdiff.mp hx.2.2.1).1
      exact ⟨p, hp, hx.notMem_main⟩)
  else (0, 0)

/-- Definitional equality for `contribDiagRep`. -/
theorem contribDiagRep_def (c : ℕ × ℕ → ℕ) (m n k : ℕ) :
    contribDiagRep c m n k =
      if h : IsContributingDiag c m n k then
        Classical.choose (show ∃ p ∈ Finset.gridDiag m n k, c p ∉ diagColorSet c m n m by
          obtain ⟨x, hx⟩ := h
          obtain ⟨p, hp, rfl⟩ := mem_diagColorSet_iff.mp (Finset.mem_sdiff.mp hx.2.2.1).1
          exact ⟨p, hp, hx.notMem_main⟩)
      else (0, 0) :=
  rfl

/-- Specification of `contribDiagRep` on a contributing off-diagonal `D_k`. -/
theorem contribDiagRep_spec {c : ℕ × ℕ → ℕ} {m n k : ℕ} (h : IsContributingDiag c m n k) :
    contribDiagRep c m n k ∈ Finset.gridDiag m n k ∧
      c (contribDiagRep c m n k) ∉ diagColorSet c m n m := by
  rw [contribDiagRep_def, dite_eq_left_of_eq_true (eq_true h)]
  exact Classical.choose_spec (show ∃ p ∈ Finset.gridDiag m n k, c p ∉ diagColorSet c m n m by
    obtain ⟨x, hx⟩ := h
    obtain ⟨p, hp, rfl⟩ := mem_diagColorSet_iff.mp (Finset.mem_sdiff.mp hx.2.2.1).1
    exact ⟨p, hp, hx.notMem_main⟩)

/-- Distinct contributing off-diagonals have distinct representative colors in a rainbow-free
coloring (`m ≤ n`). -/
theorem c_contribDiagRep_ne {c : ℕ × ℕ → ℕ} {m n k₁ k₂ : ℕ}
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c) (hmn : m ≤ n)
    (hk₁ : IsContributingDiag c m n k₁) (hk₂ : IsContributingDiag c m n k₂) (hne : k₁ ≠ k₂) :
    c (contribDiagRep c m n k₁) ≠ c (contribDiagRep c m n k₂) := by
  obtain ⟨x₁, hx₁⟩ := hk₁
  obtain ⟨hp₁, hcp₁⟩ := contribDiagRep_spec ⟨x₁, hx₁⟩
  obtain ⟨hp₂, hcp₂⟩ := contribDiagRep_spec hk₂
  have hx₁_eq : x₁ = c (contribDiagRep c m n k₁) :=
    Finset.card_le_one.mp (lem_one_distinct_color hfree hmn)
      x₁ hx₁.2.2.1 (c (contribDiagRep c m n k₁))
      (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem c hp₁, hcp₁⟩)
  intro hEq
  exact hx₁.notMem_of_ne hfree hmn hk₂ hne.symm
    (hx₁_eq ▸ hEq ▸ Finset.mem_image_of_mem c hp₂)

/-- Monotonicity of representative coordinates along contributing off-diagonals `k₁ < k₂` in an
exact rainbow-free `(m + n + 1)`-coloring (`3 ≤ m ≤ n`): `(rep k₂).1 ≤ (rep k₁).1` and
`(rep k₁).2 ≤ (rep k₂).2`. -/
theorem contribDiagRep_coords_mono {c : ℕ × ℕ → ℕ} {m n k₁ k₂ : ℕ}
    (hm : 3 ≤ m) (hmn : m ≤ n)
    (hexact : (Finset.gridBox m n).IsExactColoring (Finset.Icc 1 (m + n + 1)) c)
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c)
    (hk₁ : IsContributingDiag c m n k₁) (hk₂ : IsContributingDiag c m n k₂) (hlt : k₁ < k₂) :
    (contribDiagRep c m n k₂).1 ≤ (contribDiagRep c m n k₁).1 ∧
      (contribDiagRep c m n k₁).2 ≤ (contribDiagRep c m n k₂).2 := by
  obtain ⟨hp₁_diag, hcp₁⟩ := contribDiagRep_spec hk₁
  obtain ⟨hp₂_diag, hcp₂⟩ := contribDiagRep_spec hk₂
  have hp₁_box : contribDiagRep c m n k₁ ∈ Finset.gridBox m n :=
    (Finset.mem_gridDiag_iff.mp hp₁_diag).1
  have hp₂_box : contribDiagRep c m n k₂ ∈ Finset.gridBox m n :=
    (Finset.mem_gridDiag_iff.mp hp₂_diag).1
  have e1 := (Finset.mem_gridDiag_iff.mp hp₁_diag).2
  have e2 := (Finset.mem_gridDiag_iff.mp hp₂_diag).2
  have hc_ne := c_contribDiagRep_ne hfree hmn hk₁ hk₂ (by omega)
  have hnojump₁ : ¬ IsJump (contribDiagRep c m n k₁) (contribDiagRep c m n k₂) := fun hj ↦
    thm_nojumpsever hm hmn hexact hfree hp₁_box hp₂_box hj hcp₁ hcp₂ hc_ne
  have hnojump₂ : ¬ IsJump (contribDiagRep c m n k₂) (contribDiagRep c m n k₁) := fun hj ↦
    thm_nojumpsever hm hmn hexact hfree hp₂_box hp₁_box hj hcp₂ hcp₁ hc_ne.symm
  rw [isJump_iff, not_and_or] at hnojump₁ hnojump₂
  refine ⟨by omega, by omega⟩

/-- Each consecutive contributing index `k ∈ consecContribDiags c m n` induces either a horizontal
step `rep (k + 1) = (rep k + (0, 1))` or a vertical step `rep k = rep (k + 1) + (1, 0)`. -/
theorem contribDiagRep_step_or {c : ℕ × ℕ → ℕ} {m n k : ℕ}
    (hm : 3 ≤ m) (hmn : m ≤ n)
    (hexact : (Finset.gridBox m n).IsExactColoring (Finset.Icc 1 (m + n + 1)) c)
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c)
    (hk : k ∈ consecContribDiags c m n) :
    IsHorizPair c m n (contribDiagRep c m n k) (contribDiagRep c m n (k + 1)) ∨
      IsVertPair c m n (contribDiagRep c m n k) (contribDiagRep c m n (k + 1)) := by
  obtain ⟨_, hk_c, hk1_c⟩ := mem_consecContribDiags_iff.mp hk
  obtain ⟨hp₁_diag, hcp₁⟩ := contribDiagRep_spec hk_c
  obtain ⟨hp₂_diag, hcp₂⟩ := contribDiagRep_spec hk1_c
  have hpair : IsConsecContribPair c m n (contribDiagRep c m n k) (contribDiagRep c m n (k + 1)) :=
    ⟨k, hp₁_diag, hp₂_diag, hk_c, hk1_c, hcp₁, hcp₂⟩
  have hnojump : ∀ x ∈ Finset.gridBox m n, ∀ y ∈ Finset.gridBox m n,
      IsJump x y → c x ∉ diagColorSet c m n m → c y ∉ diagColorSet c m n m → c x = c y := by
    intro x hx y hy hj hcx hcy
    by_contra hne
    exact thm_nojumpsever hm hmn hexact hfree hx hy hj hcx hcy hne
  exact (isVertPair_or_isHorizPair_of_no_jumps hmn hfree hnojump hpair).symm

/-- Indices `k ∈ consecContribDiags c m n` where the canonical representative path takes a
horizontal step `(rep k, rep (k + 1))`. -/
noncomputable def horizContribSteps (c : ℕ × ℕ → ℕ) (m n : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun k ↦
    IsHorizPair c m n (contribDiagRep c m n k) (contribDiagRep c m n (k + 1)))
    (Classical.decPred _) (consecContribDiags c m n)

/-- Indices `k ∈ consecContribDiags c m n` where the canonical representative path takes a
vertical step `(rep k, rep (k + 1))`. -/
noncomputable def vertContribSteps (c : ℕ × ℕ → ℕ) (m n : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun k ↦
    IsVertPair c m n (contribDiagRep c m n k) (contribDiagRep c m n (k + 1)))
    (Classical.decPred _) (consecContribDiags c m n)

/-- Partition of `consecContribDiags c m n` into horizontal and vertical representative steps. -/
theorem card_horiz_add_card_vert_steps {c : ℕ × ℕ → ℕ} {m n : ℕ}
    (hm : 3 ≤ m) (hmn : m ≤ n)
    (hexact : (Finset.gridBox m n).IsExactColoring (Finset.Icc 1 (m + n + 1)) c)
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c) :
    (horizContribSteps c m n).card + (vertContribSteps c m n).card =
      (consecContribDiags c m n).card := by
  have hunion : horizContribSteps c m n ∪ vertContribSteps c m n = consecContribDiags c m n := by
    ext k
    simp only [horizContribSteps, vertContribSteps, Finset.mem_union,
      @Finset.mem_filter ℕ _ (Classical.decPred _)]
    constructor
    · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
    · intro hk
      rcases contribDiagRep_step_or hm hmn hexact hfree hk with hh | hv
      · exact Or.inl ⟨hk, hh⟩
      · exact Or.inr ⟨hk, hv⟩
  have hdisj : Disjoint (horizContribSteps c m n) (vertContribSteps c m n) := by
    rw [Finset.disjoint_left]
    intro k hh hv
    simp only [horizContribSteps, vertContribSteps,
      @Finset.mem_filter ℕ _ (Classical.decPred _)] at hh hv
    have heq := hh.2.2
    have hfst := hv.2.2.1
    rw [heq] at hfst
    dsimp at hfst
    omega
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private theorem contribDiagRep_fst_anti {c : ℕ × ℕ → ℕ} {m n k₁ k₂ : ℕ}
    (hm : 3 ≤ m) (hmn : m ≤ n)
    (hexact : (Finset.gridBox m n).IsExactColoring (Finset.Icc 1 (m + n + 1)) c)
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c)
    (hk₁ : IsContributingDiag c m n k₁) (hk₂ : IsContributingDiag c m n k₂) (hle : k₁ ≤ k₂) :
    (contribDiagRep c m n k₂).1 ≤ (contribDiagRep c m n k₁).1 := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact (contribDiagRep_coords_mono hm hmn hexact hfree hk₁ hk₂ hlt).1

private theorem contribDiagRep_snd_mono {c : ℕ × ℕ → ℕ} {m n k₁ k₂ : ℕ}
    (hm : 3 ≤ m) (hmn : m ≤ n)
    (hexact : (Finset.gridBox m n).IsExactColoring (Finset.Icc 1 (m + n + 1)) c)
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c)
    (hk₁ : IsContributingDiag c m n k₁) (hk₂ : IsContributingDiag c m n k₂) (hle : k₁ ≤ k₂) :
    (contribDiagRep c m n k₁).2 ≤ (contribDiagRep c m n k₂).2 := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact (contribDiagRep_coords_mono hm hmn hexact hfree hk₁ hk₂ hlt).2

/-- **Maximum Horizontal and Vertical Representative Steps**: in an exact rainbow-free
`(m + n + 1)`-coloring of `[m] × [n]` (`3 ≤ m ≤ n`), there are at most `n - 1` horizontal
representative steps and at most `m - 1` vertical representative steps. -/
theorem lem_max_hor_vert_steps {c : ℕ × ℕ → ℕ} {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n)
    (hexact : (Finset.gridBox m n).IsExactColoring (Finset.Icc 1 (m + n + 1)) c)
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c) :
    (horizContribSteps c m n).card ≤ n - 1 ∧ (vertContribSteps c m n).card ≤ m - 1 := by
  refine ⟨?_, ?_⟩
  · have hmaps : Set.MapsTo (fun k ↦ (contribDiagRep c m n k).2)
        (horizContribSteps c m n : Set ℕ) (Finset.Icc 1 (n - 1) : Set ℕ) := by
      intro k hk
      dsimp only
      simp only [Finset.mem_coe, horizContribSteps,
        @Finset.mem_filter ℕ _ (Classical.decPred _)] at hk
      obtain ⟨_, hα, hβ, _, _, _, _⟩ := hk.2.1
      have hα_b := Finset.mem_gridBox_iff.mp (Finset.mem_gridDiag_iff.mp hα).1
      have hβ_b := Finset.mem_gridBox_iff.mp (Finset.mem_gridDiag_iff.mp hβ).1
      have hsnd : (contribDiagRep c m n (k + 1)).2 = (contribDiagRep c m n k).2 + 1 :=
        congrArg Prod.snd hk.2.2
      exact Finset.mem_Icc.mpr ⟨hα_b.2.2.1, by omega⟩
    have hinj : Set.InjOn (fun k ↦ (contribDiagRep c m n k).2)
        (horizContribSteps c m n : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ hEq
      dsimp only at hEq
      simp only [Finset.mem_coe, horizContribSteps,
        @Finset.mem_filter ℕ _ (Classical.decPred _)] at hk₁ hk₂
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · have hsnd : (contribDiagRep c m n (k₁ + 1)).2 = (contribDiagRep c m n k₁).2 + 1 :=
          congrArg Prod.snd hk₁.2.2
        have hmono := contribDiagRep_snd_mono hm hmn hexact hfree
          (mem_consecContribDiags_iff.mp hk₁.1).2.2
          (mem_consecContribDiags_iff.mp hk₂.1).2.1 (by omega)
        omega
      · rfl
      · have hsnd : (contribDiagRep c m n (k₂ + 1)).2 = (contribDiagRep c m n k₂).2 + 1 :=
          congrArg Prod.snd hk₂.2.2
        have hmono := contribDiagRep_snd_mono hm hmn hexact hfree
          (mem_consecContribDiags_iff.mp hk₂.1).2.2
          (mem_consecContribDiags_iff.mp hk₁.1).2.1 (by omega)
        omega
    calc (horizContribSteps c m n).card
        ≤ (Finset.Icc 1 (n - 1)).card := Finset.card_le_card_of_injOn _ hmaps hinj
      _ = n - 1 := by rw [Nat.card_Icc]; omega
  · have hmaps : Set.MapsTo (fun k ↦ (contribDiagRep c m n (k + 1)).1)
        (vertContribSteps c m n : Set ℕ) (Finset.Icc 1 (m - 1) : Set ℕ) := by
      intro k hk
      dsimp only
      simp only [Finset.mem_coe, vertContribSteps,
        @Finset.mem_filter ℕ _ (Classical.decPred _)] at hk
      obtain ⟨_, hα, hβ, _, _, _, _⟩ := hk.2.1
      have hα_b := Finset.mem_gridBox_iff.mp (Finset.mem_gridDiag_iff.mp hα).1
      have hβ_b := Finset.mem_gridBox_iff.mp (Finset.mem_gridDiag_iff.mp hβ).1
      have hfst := hk.2.2.1
      exact Finset.mem_Icc.mpr ⟨hβ_b.1, by omega⟩
    have hinj : Set.InjOn (fun k ↦ (contribDiagRep c m n (k + 1)).1)
        (vertContribSteps c m n : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ hEq
      dsimp only at hEq
      simp only [Finset.mem_coe, vertContribSteps,
        @Finset.mem_filter ℕ _ (Classical.decPred _)] at hk₁ hk₂
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · have hfst := hk₂.2.2.1
        have hmono := contribDiagRep_fst_anti hm hmn hexact hfree
          (mem_consecContribDiags_iff.mp hk₁.1).2.2
          (mem_consecContribDiags_iff.mp hk₂.1).2.1 (by omega)
        omega
      · rfl
      · have hfst := hk₁.2.2.1
        have hmono := contribDiagRep_fst_anti hm hmn hexact hfree
          (mem_consecContribDiags_iff.mp hk₂.1).2.2
          (mem_consecContribDiags_iff.mp hk₁.1).2.1 (by omega)
        omega
    calc (vertContribSteps c m n).card
        ≤ (Finset.Icc 1 (m - 1)).card := Finset.card_le_card_of_injOn _ hmaps hinj
      _ = m - 1 := by rw [Nat.card_Icc]; omega

private theorem four_mul_logb_lt {m : ℕ} (hm : 8 ≤ m) :
    4 * Real.logb 2 (m : ℝ) < (m : ℝ) + 6 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hpow_nat : ∀ k : ℕ, 4 ≤ k → 4 * (k + 1) < 2 ^ k + 6 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have h2k : 16 ≤ 2 ^ k := calc
        16 = 2 ^ 4 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      rw [pow_succ']
      omega
  obtain ⟨k, hk_def⟩ : ∃ k, k = Nat.log 2 m := ⟨_, rfl⟩
  have hk4 : 3 ≤ k := by
    rw [hk_def]
    exact Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2 ^ 3 ≤ m)
  have hm_lt : m < 2 ^ (k + 1) := by
    rw [hk_def]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  have hm_ge : 2 ^ k ≤ m := by
    rw [hk_def]
    exact Nat.pow_log_le_self 2 (by omega)
  have hlog_lt : Real.logb 2 (m : ℝ) < (k + 1 : ℕ) := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) hm_pos, Real.rpow_natCast]
    exact_mod_cast hm_lt
  rcases eq_or_lt_of_le hk4 with hk3 | hk4'
  · subst hk3
    have hm_lt16 : m < 16 := by omega
    have hpow4 : m ^ 4 < 2 ^ (m + 6) := by
      rcases (by omega : m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hpow4_r : ((m : ℝ) ^ (4 : ℝ)) < (2 : ℝ) ^ ((m : ℝ) + 6) := by
      have hcast : ((m ^ 4 : ℕ) : ℝ) < ((2 ^ (m + 6) : ℕ) : ℝ) := by exact_mod_cast hpow4
      push_cast at hcast
      rw [← Real.rpow_natCast, ← Real.rpow_natCast] at hcast
      push_cast at hcast
      exact hcast
    have hlog4_lt : Real.logb 2 ((m : ℝ) ^ (4 : ℝ)) < (m : ℝ) + 6 :=
      (Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity)).mpr hpow4_r
    rw [Real.logb_rpow_eq_mul_logb_of_pos hm_pos] at hlog4_lt
    linarith
  · have h1 := hpow_nat k hk4'
    have h1_r : (4 * ((k + 1 : ℕ) : ℝ)) < ((2 ^ k : ℕ) : ℝ) + 6 := by
      exact_mod_cast h1
    have h2k_r : ((2 ^ k : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
    linarith

private theorem exists_dist_two_of_four {A B : Finset ℕ}
    (hcard : 4 ≤ (A ∪ B).card) (hAne : A.Nonempty) (hBne : B.Nonempty) :
    ∃ a ∈ A, ∃ b ∈ B, 2 ≤ a - b ∨ 2 ≤ b - a := by
  have hABne : (A ∪ B).Nonempty := hAne.mono Finset.subset_union_left
  let m := (A ∪ B).min' hABne
  let M := (A ∪ B).max' hABne
  have hm_mem : m ∈ A ∪ B := Finset.min'_mem _ _
  have hM_mem : M ∈ A ∪ B := Finset.max'_mem _ _
  have hm_le_M : m ≤ M := Finset.min'_le _ _ hM_mem
  have hsub_icc : A ∪ B ⊆ Finset.Icc m M := fun x hx ↦
    Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hx, Finset.le_max' _ _ hx⟩
  have hicc_card := Finset.card_le_card hsub_icc
  rw [Nat.card_Icc] at hicc_card
  have hgap : m + 3 ≤ M := by omega
  rcases Finset.mem_union.mp hm_mem with hmA | hmB <;>
    rcases Finset.mem_union.mp hM_mem with hMA | hMB
  · obtain ⟨b₀, hb₀⟩ := hBne
    have hb₀_mem : b₀ ∈ A ∪ B := Finset.mem_union_right _ hb₀
    have hm_b : m ≤ b₀ := Finset.min'_le _ _ hb₀_mem
    have hb_M : b₀ ≤ M := Finset.le_max' _ _ hb₀_mem
    by_cases h1 : 2 ≤ b₀ - m
    · exact ⟨m, hmA, b₀, hb₀, Or.inr h1⟩
    · exact ⟨M, hMA, b₀, hb₀, Or.inl (by omega)⟩
  · exact ⟨m, hmA, M, hMB, Or.inr (by omega)⟩
  · exact ⟨M, hMA, m, hmB, Or.inl (by omega)⟩
  · obtain ⟨a₀, ha₀⟩ := hAne
    have ha₀_mem : a₀ ∈ A ∪ B := Finset.mem_union_left _ ha₀
    have hm_a : m ≤ a₀ := Finset.min'_le _ _ ha₀_mem
    have ha_M : a₀ ≤ M := Finset.le_max' _ _ ha₀_mem
    by_cases h1 : 2 ≤ a₀ - m
    · exact ⟨a₀, ha₀, m, hmB, Or.inl h1⟩
    · exact ⟨a₀, ha₀, M, hMB, Or.inr (by omega)⟩

/-- **Upper Bound on Representative Steps**: if `c` is an exact, rainbow-free `(m + n + 1)`-coloring
of `[m] × [n]` (`4 ≤ m ≤ n`), then either `vertContribSteps` has cardinality at most `2 * s_2 - 2`
or `horizContribSteps` has cardinality at most `2 * s_2 - 2`. -/
theorem lem_upperbound_steps {c : ℕ × ℕ → ℕ} {m n : ℕ} (hm4 : 4 ≤ m) (hmn : m ≤ n)
    (hexact : (Finset.gridBox m n).IsExactColoring (Finset.Icc 1 (m + n + 1)) c)
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c) :
    (vertContribSteps c m n).card ≤ 2 * mainFirstIndex c m 2 - 2 ∨
      (horizContribSteps c m n).card ≤ 2 * mainFirstIndex c m 2 - 2 := by
  classical
  have hm3 : 3 ≤ m := by omega
  have h4 : 4 ≤ (diagColorSet c m n m).card := by
    by_contra hlt
    exact thm_main3colors hm3 hmn hexact hfree (by omega)
  let s₂ := mainFirstIndex c m 2
  have hs2_ge : 2 ≤ s₂ := by
    have hpow := two_pow_sub_one_le_mainFirstIndex hfree hmn (by decide : 1 ≤ 2) (by omega)
    simpa [s₂] using hpow
  have hs3_le : mainFirstIndex c m 3 ≤ m :=
    (Finset.mem_Icc.mp (mainFirstIndex_mem_Icc c hmn (by decide : 1 ≤ 3) (by omega))).2
  have hdouble : 2 * s₂ ≤ mainFirstIndex c m 3 :=
    two_mul_mainFirstIndex_le_succ hfree hmn (by decide : 1 ≤ 2) (by omega)
  have h4s2 : 4 * s₂ ≤ m := by
    have hs4_le : mainFirstIndex c m 4 ≤ m :=
      (Finset.mem_Icc.mp (mainFirstIndex_mem_Icc c hmn (by decide : 1 ≤ 4) h4)).2
    have hdouble3 : 2 * mainFirstIndex c m 3 ≤ mainFirstIndex c m 4 :=
      two_mul_mainFirstIndex_le_succ hfree hmn (by decide : 1 ≤ 3) h4
    omega
  let P := consecContribDiags c m n
  let P_h := horizContribSteps c m n
  let P_v := vertContribSteps c m n
  let P_W := P.filter fun k ↦ inBlockW c m n (contribDiagRep c m n k) ∨
    inBlockW c m n (contribDiagRep c m n (k + 1))
  let P_Y := P.filter fun k ↦ ¬ (inBlockW c m n (contribDiagRep c m n k) ∨
    inBlockW c m n (contribDiagRep c m n (k + 1)))
  have hPY_in_Y : ∀ k ∈ P_Y, inBlockY1 c m n (contribDiagRep c m n k) ∧
      inBlockY1 c m n (contribDiagRep c m n (k + 1)) ∨
      inBlockY2 c m n (contribDiagRep c m n k) ∧
      inBlockY2 c m n (contribDiagRep c m n (k + 1)) := by
    intro k hk
    obtain ⟨hkP, hk_notW⟩ := Finset.mem_filter.mp hk
    push Not at hk_notW
    obtain ⟨_, hk_c, hk1_c⟩ := mem_consecContribDiags_iff.mp hkP
    have hα_box := (Finset.mem_gridDiag_iff.mp (contribDiagRep_spec hk_c).1).1
    have hβ_box := (Finset.mem_gridDiag_iff.mp (contribDiagRep_spec hk1_c).1).1
    have hαY := (inBlockW_or_inBlockY hfree hmn (by omega) hα_box).resolve_left hk_notW.1
    have hβY := (inBlockW_or_inBlockY hfree hmn (by omega) hβ_box).resolve_left hk_notW.2
    rcases hαY with hα1 | hα2 <;> rcases hβY with hβ1 | hβ2
    · exact Or.inl ⟨hα1, hβ1⟩
    · exfalso
      have hstep := contribDiagRep_step_or hm3 hmn hexact hfree hkP
      rcases hstep with hh | hv
      · have hfst := congrArg Prod.fst hh.2
        have h1 := hα1.2.2.1
        have h2 := hβ2.2.2.1
        omega
      · have hfst := hv.2.1
        have h1 := hα1.2.2.1
        have h2 := hβ2.2.2.1
        omega
    · exfalso
      have hstep := contribDiagRep_step_or hm3 hmn hexact hfree hkP
      rcases hstep with hh | hv
      · have hfst := congrArg Prod.fst hh.2
        have h1 := hα2.2.2.1
        have h2 := hβ1.2.2.1
        omega
      · have hfst := hv.2.1
        have h1 := hα2.2.2.1
        have h2 := hβ1.2.2.1
        omega
    · exact Or.inr ⟨hα2, hβ2⟩
  let P_Y1 := P_Y.filter fun k ↦ inBlockY1 c m n (contribDiagRep c m n k) ∧
    inBlockY1 c m n (contribDiagRep c m n (k + 1))
  let P_Y2 := P_Y.filter fun k ↦ inBlockY2 c m n (contribDiagRep c m n k) ∧
    inBlockY2 c m n (contribDiagRep c m n (k + 1))
  have hPY_union : P_Y1 ∪ P_Y2 = P_Y := by
    ext k
    simp only [P_Y1, P_Y2, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
    · intro hk
      rcases hPY_in_Y k hk with h1 | h2
      · exact Or.inl ⟨hk, h1⟩
      · exact Or.inr ⟨hk, h2⟩
  let P_Y1h := P_Y1.filter fun k ↦
    IsHorizPair c m n (contribDiagRep c m n k) (contribDiagRep c m n (k + 1))
  let P_Y1v := P_Y1.filter fun k ↦
    IsVertPair c m n (contribDiagRep c m n k) (contribDiagRep c m n (k + 1))
  let P_Y2h := P_Y2.filter fun k ↦
    IsHorizPair c m n (contribDiagRep c m n k) (contribDiagRep c m n (k + 1))
  let P_Y2v := P_Y2.filter fun k ↦
    IsVertPair c m n (contribDiagRep c m n k) (contribDiagRep c m n (k + 1))
  have hY1h_le : P_Y1h.card ≤ s₂ - 1 := by
    have hmaps : Set.MapsTo (fun k ↦ (contribDiagRep c m n k).2)
        (P_Y1h : Set ℕ) (Finset.Icc 1 (s₂ - 1) : Set ℕ) := by
      intro k hk
      dsimp only [s₂]
      obtain ⟨hk1, hh⟩ := Finset.mem_filter.mp hk
      have hα1 := (Finset.mem_filter.mp hk1).2.1
      have hβ1 := (Finset.mem_filter.mp hk1).2.2
      rw [inBlockY1_iff] at hα1 hβ1
      have hα_b := Finset.mem_gridBox_iff.mp hα1.2.1
      have hsnd : (contribDiagRep c m n (k + 1)).2 = (contribDiagRep c m n k).2 + 1 :=
        congrArg Prod.snd hh.2
      have hle := hβ1.2.2.2
      exact Finset.mem_Icc.mpr ⟨hα_b.2.2.1, by omega⟩
    have hinj : Set.InjOn (fun k ↦ (contribDiagRep c m n k).2) (P_Y1h : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ hEq
      dsimp only at hEq
      obtain ⟨hk1_1, hh₁⟩ := Finset.mem_filter.mp hk₁
      obtain ⟨hk1_2, hh₂⟩ := Finset.mem_filter.mp hk₂
      have hkP1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hk1_1).1).1
      have hkP2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hk1_2).1).1
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · have hsnd : (contribDiagRep c m n (k₁ + 1)).2 = (contribDiagRep c m n k₁).2 + 1 :=
          congrArg Prod.snd hh₁.2
        have hmono := contribDiagRep_snd_mono hm3 hmn hexact hfree
          (mem_consecContribDiags_iff.mp hkP1).2.2
          (mem_consecContribDiags_iff.mp hkP2).2.1 (by omega)
        omega
      · rfl
      · have hsnd : (contribDiagRep c m n (k₂ + 1)).2 = (contribDiagRep c m n k₂).2 + 1 :=
          congrArg Prod.snd hh₂.2
        have hmono := contribDiagRep_snd_mono hm3 hmn hexact hfree
          (mem_consecContribDiags_iff.mp hkP2).2.2
          (mem_consecContribDiags_iff.mp hkP1).2.1 (by omega)
        omega
    calc P_Y1h.card
        ≤ (Finset.Icc 1 (s₂ - 1)).card := Finset.card_le_card_of_injOn _ hmaps hinj
      _ = s₂ - 1 := by rw [Nat.card_Icc]; omega
  have hY1v_le : P_Y1v.card ≤ s₂ - 1 := by
    have hmaps : Set.MapsTo (fun k ↦ (contribDiagRep c m n k).1 - (m - s₂ + 1))
        (P_Y1v : Set ℕ) (Finset.Icc 1 (s₂ - 1) : Set ℕ) := by
      intro k hk
      dsimp only [s₂]
      obtain ⟨hk1, hv⟩ := Finset.mem_filter.mp hk
      have hα1 := (Finset.mem_filter.mp hk1).2.1
      have hβ1 := (Finset.mem_filter.mp hk1).2.2
      rw [inBlockY1_iff] at hα1 hβ1
      have hα_b := Finset.mem_gridBox_iff.mp hα1.2.1
      have hfst := hv.2.1
      have hm_lt := hβ1.2.2.1
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hinj : Set.InjOn (fun k ↦ (contribDiagRep c m n k).1 - (m - s₂ + 1))
        (P_Y1v : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ hEq
      dsimp only [s₂] at hEq
      obtain ⟨hk1_1, hv₁⟩ := Finset.mem_filter.mp hk₁
      obtain ⟨hk1_2, hv₂⟩ := Finset.mem_filter.mp hk₂
      have hkP1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hk1_1).1).1
      have hkP2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hk1_2).1).1
      have hβ1_1 := (Finset.mem_filter.mp hk1_1).2.2
      have hβ1_2 := (Finset.mem_filter.mp hk1_2).2.2
      rw [inBlockY1_iff] at hβ1_1 hβ1_2
      have hm_lt1 := hβ1_1.2.2.1
      have hm_lt2 := hβ1_2.2.2.1
      have hfst1 := hv₁.2.1
      have hfst2 := hv₂.2.1
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · have hmono := contribDiagRep_fst_anti hm3 hmn hexact hfree
          (mem_consecContribDiags_iff.mp hkP1).2.2
          (mem_consecContribDiags_iff.mp hkP2).2.1 (by omega)
        omega
      · rfl
      · have hmono := contribDiagRep_fst_anti hm3 hmn hexact hfree
          (mem_consecContribDiags_iff.mp hkP2).2.2
          (mem_consecContribDiags_iff.mp hkP1).2.1 (by omega)
        omega
    calc P_Y1v.card
        ≤ (Finset.Icc 1 (s₂ - 1)).card := Finset.card_le_card_of_injOn _ hmaps hinj
      _ = s₂ - 1 := by rw [Nat.card_Icc]; omega
  have hY2h_le : P_Y2h.card ≤ s₂ - 1 := by
    have hmaps : Set.MapsTo (fun k ↦ (contribDiagRep c m n (k + 1)).2 - (n - s₂ + 1))
        (P_Y2h : Set ℕ) (Finset.Icc 1 (s₂ - 1) : Set ℕ) := by
      intro k hk
      dsimp only [s₂]
      obtain ⟨hk2, hh⟩ := Finset.mem_filter.mp hk
      have hα2 := (Finset.mem_filter.mp hk2).2.1
      have hβ2 := (Finset.mem_filter.mp hk2).2.2
      rw [inBlockY2_iff] at hα2 hβ2
      have hβ_b := Finset.mem_gridBox_iff.mp hβ2.2.1
      have hsnd : (contribDiagRep c m n (k + 1)).2 = (contribDiagRep c m n k).2 + 1 :=
        congrArg Prod.snd hh.2
      have hn_lt := hα2.2.2.2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hinj : Set.InjOn (fun k ↦ (contribDiagRep c m n (k + 1)).2 - (n - s₂ + 1))
        (P_Y2h : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ hEq
      dsimp only [s₂] at hEq
      obtain ⟨hk2_1, hh₁⟩ := Finset.mem_filter.mp hk₁
      obtain ⟨hk2_2, hh₂⟩ := Finset.mem_filter.mp hk₂
      have hkP1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hk2_1).1).1
      have hkP2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hk2_2).1).1
      have hα2_1 := (Finset.mem_filter.mp hk2_1).2.1
      have hα2_2 := (Finset.mem_filter.mp hk2_2).2.1
      rw [inBlockY2_iff] at hα2_1 hα2_2
      have hn_lt1 := hα2_1.2.2.2
      have hn_lt2 := hα2_2.2.2.2
      have hsnd1 : (contribDiagRep c m n (k₁ + 1)).2 = (contribDiagRep c m n k₁).2 + 1 :=
        congrArg Prod.snd hh₁.2
      have hsnd2 : (contribDiagRep c m n (k₂ + 1)).2 = (contribDiagRep c m n k₂).2 + 1 :=
        congrArg Prod.snd hh₂.2
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · have hmono := contribDiagRep_snd_mono hm3 hmn hexact hfree
          (mem_consecContribDiags_iff.mp hkP1).2.2
          (mem_consecContribDiags_iff.mp hkP2).2.1 (by omega)
        omega
      · rfl
      · have hmono := contribDiagRep_snd_mono hm3 hmn hexact hfree
          (mem_consecContribDiags_iff.mp hkP2).2.2
          (mem_consecContribDiags_iff.mp hkP1).2.1 (by omega)
        omega
    calc P_Y2h.card
        ≤ (Finset.Icc 1 (s₂ - 1)).card := Finset.card_le_card_of_injOn _ hmaps hinj
      _ = s₂ - 1 := by rw [Nat.card_Icc]; omega
  have hY2v_le : P_Y2v.card ≤ s₂ - 1 := by
    have hmaps : Set.MapsTo (fun k ↦ (contribDiagRep c m n (k + 1)).1)
        (P_Y2v : Set ℕ) (Finset.Icc 1 (s₂ - 1) : Set ℕ) := by
      intro k hk
      dsimp only [s₂]
      obtain ⟨hk2, hv⟩ := Finset.mem_filter.mp hk
      have hα2 := (Finset.mem_filter.mp hk2).2.1
      have hβ2 := (Finset.mem_filter.mp hk2).2.2
      rw [inBlockY2_iff] at hα2 hβ2
      have hβ_b := Finset.mem_gridBox_iff.mp hβ2.2.1
      have hfst := hv.2.1
      have hle := hα2.2.2.1
      exact Finset.mem_Icc.mpr ⟨hβ_b.1, by omega⟩
    have hinj : Set.InjOn (fun k ↦ (contribDiagRep c m n (k + 1)).1) (P_Y2v : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ hEq
      dsimp only at hEq
      obtain ⟨hk2_1, hv₁⟩ := Finset.mem_filter.mp hk₁
      obtain ⟨hk2_2, hv₂⟩ := Finset.mem_filter.mp hk₂
      have hkP1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hk2_1).1).1
      have hkP2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hk2_2).1).1
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · have hfst := hv₂.2.1
        have hmono := contribDiagRep_fst_anti hm3 hmn hexact hfree
          (mem_consecContribDiags_iff.mp hkP1).2.2
          (mem_consecContribDiags_iff.mp hkP2).2.1 (by omega)
        omega
      · rfl
      · have hfst := hv₁.2.1
        have hmono := contribDiagRep_fst_anti hm3 hmn hexact hfree
          (mem_consecContribDiags_iff.mp hkP2).2.2
          (mem_consecContribDiags_iff.mp hkP1).2.1 (by omega)
        omega
    calc P_Y2v.card
        ≤ (Finset.Icc 1 (s₂ - 1)).card := Finset.card_le_card_of_injOn _ hmaps hinj
      _ = s₂ - 1 := by rw [Nat.card_Icc]; omega
  have hPY_card : P_Y.card ≤ 4 * s₂ - 4 := by
    have hsub1 : P_Y1 ⊆ P_Y1h ∪ P_Y1v := by
      intro k hk
      have hkP := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1
      rcases contribDiagRep_step_or hm3 hmn hexact hfree hkP with hh | hv
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, hh⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk, hv⟩)
    have hsub2 : P_Y2 ⊆ P_Y2h ∪ P_Y2v := by
      intro k hk
      have hkP := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1
      rcases contribDiagRep_step_or hm3 hmn hexact hfree hkP with hh | hv
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, hh⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk, hv⟩)
    have h1 := (Finset.card_le_card hsub1).trans (Finset.card_union_le _ _)
    have h2 := (Finset.card_le_card hsub2).trans (Finset.card_union_le _ _)
    have h3 := (Finset.card_le_card hPY_union.symm.subset).trans (Finset.card_union_le _ _)
    omega
  have hPW_ge4 : 4 ≤ P_W.card := by
    have hsum_PW : P_W.card + P_Y.card = P.card :=
      Finset.card_filter_add_card_filter_not _
    have hP_lb := lem_consecutivecontributing hm3 hmn hexact hfree
    have hdiv_le : (m : ℝ) / (s₂ : ℝ) ≤ (m : ℝ) / 2 := by
      have hs2_r : (2 : ℝ) ≤ (s₂ : ℝ) := by exact_mod_cast hs2_ge
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hs2_r
    have hlog_mono : Real.logb 2 ((m : ℝ) / (s₂ : ℝ)) ≤ Real.logb 2 ((m : ℝ) / 2) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hdiv_le
    have hlog_div2 : Real.logb 2 ((m : ℝ) / 2) = Real.logb 2 (m : ℝ) - 1 := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hmul : (m : ℝ) / 2 * 2 = (m : ℝ) := by ring
      have h1 : Real.logb 2 ((m : ℝ) / 2 * 2) =
          Real.logb 2 ((m : ℝ) / 2) + Real.logb 2 2 :=
        Real.logb_mul (by positivity) (by norm_num)
      rw [hmul, Real.logb_self_eq_one (by norm_num)] at h1
      linarith
    have hm8 : 8 ≤ m := by omega
    have hlog4 : 4 * Real.logb 2 (m : ℝ) < (m : ℝ) + 6 := four_mul_logb_lt hm8
    have hmn_r : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    have h4s2_r : 4 * (s₂ : ℝ) ≤ (m : ℝ) := by exact_mod_cast h4s2
    have hPY_r : (P_Y.card : ℝ) ≤ 4 * (s₂ : ℝ) - 4 := by
      have hcast : ((P_Y.card + 4 : ℕ) : ℝ) ≤ ((4 * s₂ : ℕ) : ℝ) :=
        by exact_mod_cast (by omega : P_Y.card + 4 ≤ 4 * s₂)
      push_cast at hcast
      linarith
    have hsum_r : (P_W.card : ℝ) + (P_Y.card : ℝ) = (P.card : ℝ) := by exact_mod_cast hsum_PW
    have hPW_r : (3 : ℝ) < (P_W.card : ℝ) := by linarith
    have h3_lt : 3 < P_W.card := by exact_mod_cast hPW_r
    omega
  let P_Wh := P_W.filter fun k ↦
    IsHorizPair c m n (contribDiagRep c m n k) (contribDiagRep c m n (k + 1))
  let P_Wv := P_W.filter fun k ↦
    IsVertPair c m n (contribDiagRep c m n k) (contribDiagRep c m n (k + 1))
  have hPW_union : P_Wh ∪ P_Wv = P_W := by
    ext k
    simp only [P_Wh, P_Wv, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
    · intro hk
      have hkP := (Finset.mem_filter.mp hk).1
      rcases contribDiagRep_step_or hm3 hmn hexact hfree hkP with hh | hv
      · exact Or.inl ⟨hk, hh⟩
      · exact Or.inr ⟨hk, hv⟩
  have hno_both_W : ¬ (P_Wh.Nonempty ∧ P_Wv.Nonempty) := by
    rintro ⟨hWh_ne, hWv_ne⟩
    obtain ⟨kh, hkh, kv, hkv, hdist⟩ := exists_dist_two_of_four
      (hPW_union.symm ▸ hPW_ge4) hWh_ne hWv_ne
    obtain ⟨hkh_W, hh⟩ := Finset.mem_filter.mp hkh
    obtain ⟨hkv_W, hv⟩ := Finset.mem_filter.mp hkv
    have hv_c1 : IsContributingDiag c m n kv :=
      (mem_consecContribDiags_iff.mp (Finset.mem_filter.mp hkv_W).1).2.1
    have hv_c2 : IsContributingDiag c m n (kv + 1) :=
      (mem_consecContribDiags_iff.mp (Finset.mem_filter.mp hkv_W).1).2.2
    have hh_c1 : IsContributingDiag c m n kh :=
      (mem_consecContribDiags_iff.mp (Finset.mem_filter.mp hkh_W).1).2.1
    have hh_c2 : IsContributingDiag c m n (kh + 1) :=
      (mem_consecContribDiags_iff.mp (Finset.mem_filter.mp hkh_W).1).2.2
    have hv1 : contribDiagRep c m n kv ∈ Finset.gridDiag m n kv :=
      (contribDiagRep_spec hv_c1).1
    have hv2 : contribDiagRep c m n (kv + 1) ∈ Finset.gridDiag m n (kv + 1) :=
      (contribDiagRep_spec hv_c2).1
    have hh1 : contribDiagRep c m n kh ∈ Finset.gridDiag m n kh :=
      (contribDiagRep_spec hh_c1).1
    have hh2 : contribDiagRep c m n (kh + 1) ∈ Finset.gridDiag m n (kh + 1) :=
      (contribDiagRep_spec hh_c2).1
    have hdisj_pts : Disjoint
        ({contribDiagRep c m n kv, contribDiagRep c m n (kv + 1)} : Finset (ℕ × ℕ))
        {contribDiagRep c m n kh, contribDiagRep c m n (kh + 1)} := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      have huv_d : u ∈ Finset.gridDiag m n kv ∨ u ∈ Finset.gridDiag m n (kv + 1) := by
        rcases Finset.mem_insert.mp hu1 with rfl | hu1'
        · exact Or.inl hv1
        · rw [Finset.mem_singleton.mp hu1']
          exact Or.inr hv2
      have huh_d : u ∈ Finset.gridDiag m n kh ∨ u ∈ Finset.gridDiag m n (kh + 1) := by
        rcases Finset.mem_insert.mp hu2 with rfl | hu2'
        · exact Or.inl hh1
        · rw [Finset.mem_singleton.mp hu2']
          exact Or.inr hh2
      rcases huv_d with h1 | h1 <;> rcases huh_d with h2 | h2 <;>
        · have e1 := (Finset.mem_gridDiag_iff.mp h1).2
          have e2 := (Finset.mem_gridDiag_iff.mp h2).2
          omega
    have hdisj_cols : Disjoint
        (({contribDiagRep c m n kv, contribDiagRep c m n (kv + 1)} : Finset (ℕ × ℕ)).image c)
        (({contribDiagRep c m n kh, contribDiagRep c m n (kh + 1)} : Finset (ℕ × ℕ)).image c) := by
      rw [Finset.disjoint_left]
      intro col hc1 hc2
      rw [Finset.mem_image] at hc1 hc2
      obtain ⟨u, hu1, rfl⟩ := hc1
      obtain ⟨w, hu2, huw⟩ := hc2
      rcases Finset.mem_insert.mp hu1 with rfl | hu1' <;>
        rcases Finset.mem_insert.mp hu2 with rfl | hu2'
      · exact c_contribDiagRep_ne hfree hmn hv_c1 hh_c1 (by omega) huw.symm
      · rw [Finset.mem_singleton.mp hu2'] at huw
        exact c_contribDiagRep_ne hfree hmn hv_c1 hh_c2 (by omega) huw.symm
      · rw [Finset.mem_singleton.mp hu1'] at huw
        exact c_contribDiagRep_ne hfree hmn hv_c2 hh_c1 (by omega) huw.symm
      · rw [Finset.mem_singleton.mp hu1', Finset.mem_singleton.mp hu2'] at huw
        exact c_contribDiagRep_ne hfree hmn hv_c2 hh_c2 (by omega) huw.symm
    exact lem_hor_vert_pairs hmn hfree
      ⟨hv, hh, hdisj_pts, (Finset.mem_filter.mp hkv_W).2, (Finset.mem_filter.mp hkh_W).2⟩
      hdisj_cols
  by_cases hWh_ne : P_Wh.Nonempty
  · left
    have hWv_empty : P_Wv = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp fun hWv_ne ↦ hno_both_W ⟨hWh_ne, hWv_ne⟩
    have hPv_sub : P_v ⊆ P_Y1v ∪ P_Y2v := by
      intro k hk
      obtain ⟨hkP, hkv⟩ := (@Finset.mem_filter ℕ _ (Classical.decPred _)).mp hk
      have hkY : k ∈ P_Y := Finset.mem_filter.mpr ⟨hkP, fun hkW ↦ by
        have hk_in : k ∈ P_Wv := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hkP, hkW⟩, hkv⟩
        rw [hWv_empty] at hk_in
        exact Finset.notMem_empty k hk_in⟩
      rcases hPY_in_Y k hkY with h1 | h2
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hkY, h1⟩, hkv⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hkY, h2⟩, hkv⟩)
    have hle := (Finset.card_le_card hPv_sub).trans (Finset.card_union_le _ _)
    change P_v.card ≤ 2 * s₂ - 2
    omega
  · right
    have hWh_empty : P_Wh = ∅ := Finset.not_nonempty_iff_eq_empty.mp hWh_ne
    have hPh_sub : P_h ⊆ P_Y1h ∪ P_Y2h := by
      intro k hk
      obtain ⟨hkP, hkh⟩ := (@Finset.mem_filter ℕ _ (Classical.decPred _)).mp hk
      have hkY : k ∈ P_Y := Finset.mem_filter.mpr ⟨hkP, fun hkW ↦ by
        have hk_in : k ∈ P_Wh := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hkP, hkW⟩, hkh⟩
        rw [hWh_empty] at hk_in
        exact Finset.notMem_empty k hk_in⟩
      rcases hPY_in_Y k hkY with h1 | h2
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hkY, h1⟩, hkh⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hkY, h2⟩, hkh⟩)
    have hle := (Finset.card_le_card hPh_sub).trans (Finset.card_union_le _ _)
    change P_h.card ≤ 2 * s₂ - 2
    omega

/-- **Main Upper Bound Theorem** (Theorem ): if `c` is an exact
`(m + n + 1)`-coloring of `[m] × [n]` with `8 ≤ m ≤ n`, then `[m] × [n]` contains a rainbow
solution to `x₁ + x₂ = x₃`. -/
theorem thm_upperbound {c : ℕ × ℕ → ℕ} {m n : ℕ} (hm : 8 ≤ m) (hmn : m ≤ n)
    (hexact : (Finset.gridBox m n).IsExactColoring (Finset.Icc 1 (m + n + 1)) c) :
    (Finset.gridBox m n).HasRainbowAdd c := by
  by_contra hnot
  have hfree : (Finset.gridBox m n).IsRainbowAddFree c := hnot
  have hm3 : 3 ≤ m := by omega
  have h4 : 4 ≤ (diagColorSet c m n m).card := by
    by_contra hlt
    exact thm_main3colors hm3 hmn hexact hfree (by omega)
  set s₂ := mainFirstIndex c m 2
  have hs2_ge : 2 ≤ s₂ := by
    have hpow := two_pow_sub_one_le_mainFirstIndex hfree hmn (by decide : 1 ≤ 2) (by omega)
    simpa using hpow
  have h4s2 : 4 * s₂ ≤ m := by
    have hs4_le : mainFirstIndex c m 4 ≤ m :=
      (Finset.mem_Icc.mp (mainFirstIndex_mem_Icc c hmn (by decide : 1 ≤ 4) h4)).2
    have hdouble2 : 2 * s₂ ≤ mainFirstIndex c m 3 :=
      two_mul_mainFirstIndex_le_succ hfree hmn (by decide : 1 ≤ 2) (by omega)
    have hdouble3 : 2 * mainFirstIndex c m 3 ≤ mainFirstIndex c m 4 :=
      two_mul_mainFirstIndex_le_succ hfree hmn (by decide : 1 ≤ 3) h4
    omega
  have hP_lb := lem_consecutivecontributing hm3 hmn hexact hfree
  have hsum_hv := card_horiz_add_card_vert_steps hm3 hmn hexact hfree
  obtain ⟨hPh_max, hPv_max⟩ := lem_max_hor_vert_steps hm3 hmn hexact hfree
  have hdiv_le : (m : ℝ) / (s₂ : ℝ) ≤ (m : ℝ) / 2 := by
    have hs2_r : (2 : ℝ) ≤ (s₂ : ℝ) := by exact_mod_cast hs2_ge
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hs2_r
  have hlog_mono : Real.logb 2 ((m : ℝ) / (s₂ : ℝ)) ≤ Real.logb 2 ((m : ℝ) / 2) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hdiv_le
  have hlog_div2 : Real.logb 2 ((m : ℝ) / 2) = Real.logb 2 (m : ℝ) - 1 := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hmul : (m : ℝ) / 2 * 2 = (m : ℝ) := by ring
    have h1 : Real.logb 2 ((m : ℝ) / 2 * 2) =
        Real.logb 2 ((m : ℝ) / 2) + Real.logb 2 2 :=
      Real.logb_mul (by positivity) (by norm_num)
    rw [hmul, Real.logb_self_eq_one (by norm_num)] at h1
    linarith
  have hlog4 := four_mul_logb_lt hm
  have hmn_r : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  have h4s2_r : 4 * (s₂ : ℝ) ≤ (m : ℝ) := by exact_mod_cast h4s2
  have hsum_r : ((horizContribSteps c m n).card : ℝ) + ((vertContribSteps c m n).card : ℝ) =
      ((consecContribDiags c m n).card : ℝ) := by exact_mod_cast hsum_hv
  have hPh_max_r : ((horizContribSteps c m n).card : ℝ) ≤ (n : ℝ) - 1 := by
    have hcast : (((horizContribSteps c m n).card + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : (horizContribSteps c m n).card + 1 ≤ n)
    push_cast at hcast
    linarith
  have hPv_max_r : ((vertContribSteps c m n).card : ℝ) ≤ (m : ℝ) - 1 := by
    have hcast : (((vertContribSteps c m n).card + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (by omega : (vertContribSteps c m n).card + 1 ≤ m)
    push_cast at hcast
    linarith
  rcases lem_upperbound_steps (by omega) hmn hexact hfree with hPv_ub | hPh_ub
  · have hPv_r : ((vertContribSteps c m n).card : ℝ) ≤ 2 * (s₂ : ℝ) - 2 := by
      have hcast : (((vertContribSteps c m n).card + 2 : ℕ) : ℝ) ≤ ((2 * s₂ : ℕ) : ℝ) := by
        exact_mod_cast (by omega : (vertContribSteps c m n).card + 2 ≤ 2 * s₂)
      push_cast at hcast
      linarith
    linarith
  · have hPh_r : ((horizContribSteps c m n).card : ℝ) ≤ 2 * (s₂ : ℝ) - 2 := by
      have hcast : (((horizContribSteps c m n).card + 2 : ℕ) : ℝ) ≤ ((2 * s₂ : ℕ) : ℝ) := by
        exact_mod_cast (by omega : (horizContribSteps c m n).card + 2 ≤ 2 * s₂)
      push_cast at hcast
      linarith
    linarith

/-- **Exact Rainbow Number of `[m] × [n]` for `x₁ + x₂ = x₃`** (Theorem ):
for all `2 ≤ m ≤ n`, `(Finset.gridBox m n).rainbowSchurNumber = m + n + 1`. -/
theorem thm_final {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    (Finset.gridBox m n).rainbowSchurNumber = m + n + 1 := by
  rcases eq_or_lt_of_le hm with rfl | hm3
  · exact cor_m_eq_two rfl hmn
  · have hge : m + n + 1 ≤ (Finset.gridBox m n).rainbowSchurNumber :=
      lem_mn_lower hm hmn
    have hle : (Finset.gridBox m n).rainbowSchurNumber ≤ m + n + 1 := by
      rw [Finset.rainbowSchurNumber_le_iff]
      refine ⟨by omega, fun c hexact ↦ ?_⟩
      by_cases hm8 : 8 ≤ m
      · exact thm_upperbound hm8 hmn hexact
      · by_contra hnot
        have hfree : (Finset.gridBox m n).IsRainbowAddFree c := hnot
        have hlog := (lem_s2 hmn hfree).1
        have hlt8 : Real.logb 2 (m : ℝ) < 3 := by
          have hm8' : (m : ℝ) < 8 := by exact_mod_cast (by omega : m < 8)
          rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity)]
          have : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
          linarith
        have hfl : ⌊Real.logb 2 (m : ℝ) + 1⌋ ≤ (3 : ℤ) :=
          Int.le_of_lt_add_one (Int.floor_lt.mpr (by push_cast; linarith))
        have hcard3 : ((diagColorSet c m n m).card : ℝ) ≤ 3 := by
          have : (⌊Real.logb 2 (m : ℝ) + 1⌋ : ℝ) ≤ 3 := by exact_mod_cast hfl
          linarith
        have hcard3_nat : (diagColorSet c m n m).card ≤ 3 := by exact_mod_cast hcard3
        exact thm_main3colors hm3 hmn hexact hfree hcard3_nat
    exact le_antisymm hle hge

end PathStepsAndMainTheorems

section UnconditionalStatementsAndErrata

/-- **Unconditional Jump-Distance Lower Bound** (Proposition ): if `c` is an
exact, rainbow-free `(m + n + 1)`-coloring of `[m] × [n]` (`3 ≤ m ≤ n`) and `c δ ∉ c(D_m)`,
then `(4 * m + 9 - 6 * ⌊log₂ m + 1⌋) / 4 ≤ δ.1 + δ.2`. -/
theorem prop_upperleftlem {c : ℕ × ℕ → ℕ} {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n)
    (hexact : (Finset.gridBox m n).IsExactColoring (Finset.Icc 1 (m + n + 1)) c)
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c)
    {δ : ℕ × ℕ} (hδ : δ ∈ Finset.gridBox m n) (hcδ : c δ ∉ diagColorSet c m n m) :
    (4 * (m : ℝ) + 9 - 6 * (⌊Real.logb 2 m + 1⌋ : ℝ)) / 4 ≤
      (δ.1 : ℝ) + (δ.2 : ℝ) := by
  by_cases h2 : 2 * δ.1 ≤ m ∧ 2 * δ.2 ≤ n
  · exact (prop_upperleftlem_of_two_mul_le hm hmn hexact hfree hδ hcδ h2.1 h2.2).2
  · exfalso
    have hle : (Finset.gridBox m n).rainbowSchurNumber ≤ m + n + 1 := by
      rw [thm_final (by omega) hmn]
    exact hfree ((Finset.rainbowSchurNumber_le_iff.mp hle).2 c hexact)

/-- **Unconditional Upper Bound on Vertical/Horizontal Pairs**
(Lemma ): if `c` is an exact, rainbow-free
`(m + n + 1)`-coloring of `[m] × [n]` (`4 ≤ m ≤ n`), then the stated conditional bounds on
vertical and horizontal pairs hold. -/
theorem lem_upperbound_vert_hor_pairs {c : ℕ × ℕ → ℕ} {m n : ℕ} (hm : 4 ≤ m) (hmn : m ≤ n)
    (hexact : (Finset.gridBox m n).IsExactColoring (Finset.Icc 1 (m + n + 1)) c)
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c) :
    ((∃ h₁ h₂, IsHorizPair c m n h₁ h₂ ∧ (inBlockW c m n h₁ ∨ inBlockW c m n h₂)) →
      ((Finset.gridBox m n ×ˢ Finset.gridBox m n).filter
        fun p ↦ IsVertPair c m n p.1 p.2).card ≤ 2 * mainFirstIndex c m 2 - 2) ∧
    ((∃ v₁ v₂, IsVertPair c m n v₁ v₂ ∧ (inBlockW c m n v₁ ∨ inBlockW c m n v₂)) →
      ((Finset.gridBox m n ×ˢ Finset.gridBox m n).filter
        fun p ↦ IsHorizPair c m n p.1 p.2).card ≤ 2 * mainFirstIndex c m 2 - 2) := by
  exfalso
  have hle : (Finset.gridBox m n).rainbowSchurNumber ≤ m + n + 1 := by
    rw [thm_final (by omega) hmn]
  exact hfree ((Finset.rainbowSchurNumber_le_iff.mp hle).2 c hexact)

/-- **Unconditional Maximum Horizontal and Vertical Pairs**
(Lemma ): if `c` is an exact, rainbow-free `(m + n + 1)`-coloring
of `[m] × [n]` (`3 ≤ m ≤ n`), then there are at most `n - 1` horizontal pairs and at most
`m - 1` vertical pairs. -/
theorem lem_max_hor_vert_pairs {c : ℕ × ℕ → ℕ} {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n)
    (hexact : (Finset.gridBox m n).IsExactColoring (Finset.Icc 1 (m + n + 1)) c)
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c) :
    ((Finset.gridBox m n ×ˢ Finset.gridBox m n).filter
        fun p ↦ IsHorizPair c m n p.1 p.2).card ≤ n - 1 ∧
      ((Finset.gridBox m n ×ˢ Finset.gridBox m n).filter
        fun p ↦ IsVertPair c m n p.1 p.2).card ≤ m - 1 := by
  exfalso
  have hle : (Finset.gridBox m n).rainbowSchurNumber ≤ m + n + 1 := by
    rw [thm_final (by omega) hmn]
  exact hfree ((Finset.rainbowSchurNumber_le_iff.mp hle).2 c hexact)

/-- Concrete rainbow-free coloring of `[4] × [4]` with no jumps between distinctly colored
non-main elements, yet having two distinct horizontal pairs `{(4, 1), (4, 2)}` and
`{(3, 1), (3, 2)}` spanning the same columns `1` and `2`. -/
def adjacentHorizCounterexample : ℕ × ℕ → ℕ
  | (4, 1) => 2
  | (4, 2) => 3
  | (3, 1) => 3
  | (3, 2) => 4
  | _ => 1

/-- Verification that `adjacentHorizCounterexample` is rainbow-free on `[4] × [4]`, admits no
jumps between distinctly colored non-main elements, and has two distinct horizontal pairs
`((4, 1), (4, 2))` and `((3, 1), (3, 2))` in columns `1` and `2`. -/
theorem counterexample_adjacent_horiz_pairs :
    (Finset.gridBox 4 4).IsRainbowAddFree adjacentHorizCounterexample ∧
      (∀ x ∈ Finset.gridBox 4 4, ∀ y ∈ Finset.gridBox 4 4,
        IsJump x y →
        adjacentHorizCounterexample x ∉ diagColorSet adjacentHorizCounterexample 4 4 4 →
        adjacentHorizCounterexample y ∉ diagColorSet adjacentHorizCounterexample 4 4 4 →
        adjacentHorizCounterexample x = adjacentHorizCounterexample y) ∧
      IsHorizPair adjacentHorizCounterexample 4 4 (4, 1) (4, 2) ∧
      IsHorizPair adjacentHorizCounterexample 4 4 (3, 1) (3, 2) := by
  decide

/-- Concrete coloring on `[4] × [5]` with `(s_2, s_2) = (2, 2)` witnessing the boundary
discrepancy in the prose definition of `Y₁` and `Y₂` (`y < s_2` and `m < y + s_2`). -/
def proseYCounterexample : ℕ × ℕ → ℕ
  | (2, 2) => 2
  | _ => 1

/-- Verification that on `proseYCounterexample` (`m = 4, n = 5, s_2 = 2`), the point `(3, 2)`
misses `W` as well as the strict-`<` prose regions `Y₁` (`y < 2`) and `Y₂` (`x < 2`), whereas
`(1, 3)` belongs simultaneously to `W₁` and the `m`-bound prose region `Y₂` (`m < y + s_2`). -/
theorem counterexample_prose_Y_blocks :
    mainFirstIndex proseYCounterexample 4 2 = 2 ∧
      (3, 2) ∈ Finset.gridBox 4 5 ∧
      ¬ inBlockW proseYCounterexample 4 5 (3, 2) ∧
      ¬ (4 < (3 : ℕ) + 2 ∧ (2 : ℕ) < 2) ∧
      ¬ ((3 : ℕ) < 2 ∧ 4 < (2 : ℕ) + 2) ∧
      inBlockW1 proseYCounterexample 4 5 (1, 3) ∧
      ((1 : ℕ) < 2 ∧ 4 < (3 : ℕ) + 2) := by
  have hs2 : mainFirstIndex proseYCounterexample 4 2 = 2 := by
    have hcard : (diagColorSet proseYCounterexample 4 5 4).card = 2 := by decide
    have h1 : mainFirstIndex proseYCounterexample 4 1 = 1 :=
      mainFirstIndex_one_eq proseYCounterexample (by decide)
    have hlt : 1 < mainFirstIndex proseYCounterexample 4 2 := by
      rw [← h1]
      exact mainFirstIndex_strictMono proseYCounterexample (n := 5) (by decide) (by decide)
        (by decide) (by omega)
    have hle : mainFirstIndex proseYCounterexample 4 2 ≤ 2 := by
      by_contra hgt
      have hmem := c_diag_mem_of_lt_mainFirstIndex
        (c := proseYCounterexample) (m := 4) (i := 2) (k := 2) (by decide) (by omega)
      have hIcc : Finset.Icc 1 (2 - 1) = {1} := by decide
      rw [hIcc, Finset.image_singleton, Finset.mem_singleton, h1] at hmem
      revert hmem
      decide
    omega
  refine ⟨hs2, ?_⟩
  decide

end UnconditionalStatementsAndErrata

end Papers.arxiv_2301_10349

end
