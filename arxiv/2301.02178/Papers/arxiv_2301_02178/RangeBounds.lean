/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henning Fernau, Kshitij Gajjar, "Sum
   labelling graphs of maximum degree two", arXiv:2301.02178, https://arxiv.org/abs/2301.02178,
   DOI: https://doi.org/10.1016/j.disc.2024.113893. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2301_02178.Defs

import TauCeti.Combinatorics.SimpleGraph.PathGraph
import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Sum Range Lower Bounds, `1`-Regular Schemes, and Path Sum Labellings (`arXiv:2301.02178`)

This module formalizes Sections 1–3 of Henning Fernau and Kshitij Gajjar,
*Sum Labelling Graphs of Maximum Degree Two* (`arXiv:2301.02178`), proved under standard Lean
axioms:

- **Section 1 introductory triangle examples**:
  non-existence of a sum labelling on `cycleGraph 3` (`not_isSumGraph_fig1a`), refutation of the
  invalid `2`-isolate labelling `(1, 3, 2; 5, 4)` (`not_isSumLabeling_fig1b`), validity of
  `(1, 4, 3; 7, 5)` (`isSumLabeling_fig1c`), and `σ(C₃) = 2` (`sumNumber_c3`).
- **Section 2 Smyth's `K_n` construction and degree-spread lower bound**:
  Smyth's `(2n - 3)`-isolate sum labelling of `K_n` (`n ≥ 4`) with linear range `8n - 11`
  (`smythCompleteLabel`, `isSumLabeling_smythCompleteLabel`, `sumRangeNumber_completeGraph_le`),
  the general lower bound `2 * |V| - (Δ(G) - δ(G)) - 2 ≤ r_σ(G)`
  (`sumRangeNumber_ge_of_hasNoIsolatedVertices`), and its regular specialization
  `2 * |V| - 2 ≤ r_σ(G)` (`sumRangeNumber_ge_of_isRegularOfDegree`).
- **Section 3.1 `1`-regular graphs**: the closed-form exponential
  matching labelling `expMatchingLabel` and validity `isSumLabeling_expMatchingLabel`, the
  Ulam-like recursive sequence `ulamEdgeSeq` with closed forms `3 * 2^(k - 1)` / `3 * 2^k - 1`
  and `Θ((√2)^n)` range bounds (`ulamEdgeSeq_even`, `ulamEdgeSeq_odd`,
  `labelingRange_expMatchingLabel`, `labelingRange_expMatchingLabel_theta_sqrt_two`), the Figure 3
  `16`-vertex exponential and arithmetic-progression labellings
  (`isSumLabeling_fig3a_matching_eight`, `isSumLabeling_fig3b_matching_eight`), isomorphism of
  every finite `1`-regular graph to `matchingGraph m`
  (`exists_iso_matchingGraph_of_isRegularOfDegree_one`), and `σ(G) = 1` together with
  `2n - 2 ≤ r_σ(G) ≤ 2n - 1` (`sumNumber_eq_one_of_isRegularOfDegree_one`,
  `sumRangeNumber_bounds_of_isRegularOfDegree_one`).
- **Section 3.2 Fibonacci path scheme and Lemma 1**: path sum labellings
  `isSumLabeling_pathGraph_sum_bot_one` and `isSumLabeling_pathGraph_fiboScheme`, golden-ratio
  upper bound `fiboScheme_le_add_mul_goldenRatio_pow`, and `σ(P_n) = 1` for `n ≥ 2`
  (`sumNumber_pathGraph`), alongside `sumNumber_pathGraph_of_le_one`.

## Main declarations

- `Papers.arxiv_2301_02178.not_isSumGraph_fig1a`,
  `Papers.arxiv_2301_02178.not_isSumLabeling_fig1b`,
  `Papers.arxiv_2301_02178.isSumLabeling_fig1c`,
  `Papers.arxiv_2301_02178.sumNumber_c3`.
- `Papers.arxiv_2301_02178.smythCompleteLabel`,
  `Papers.arxiv_2301_02178.isSumLabeling_smythCompleteLabel`,
  `Papers.arxiv_2301_02178.sumRangeNumber_completeGraph_le`,
  `Papers.arxiv_2301_02178.sumRangeNumber_ge_of_hasNoIsolatedVertices`,
  `Papers.arxiv_2301_02178.sumRangeNumber_ge_of_isRegularOfDegree`.
- `Papers.arxiv_2301_02178.expMatchingLabel`,
  `Papers.arxiv_2301_02178.isSumLabeling_expMatchingLabel`,
  `Papers.arxiv_2301_02178.ulamEdgeSeq`, `Papers.arxiv_2301_02178.ulamEdgeSeq_even`,
  `Papers.arxiv_2301_02178.ulamEdgeSeq_odd`,
  `Papers.arxiv_2301_02178.labelingRange_expMatchingLabel`,
  `Papers.arxiv_2301_02178.labelingRange_expMatchingLabel_theta_sqrt_two`,
  `Papers.arxiv_2301_02178.isSumLabeling_fig3a_matching_eight`,
  `Papers.arxiv_2301_02178.isSumLabeling_fig3b_matching_eight`,
  `Papers.arxiv_2301_02178.exists_iso_matchingGraph_of_isRegularOfDegree_one`,
  `Papers.arxiv_2301_02178.sumNumber_eq_one_of_isRegularOfDegree_one`,
  `Papers.arxiv_2301_02178.sumRangeNumber_bounds_of_isRegularOfDegree_one`.
- `Papers.arxiv_2301_02178.isSumLabeling_pathGraph_sum_bot_one`,
  `Papers.arxiv_2301_02178.sumNumber_pathGraph`,
  `Papers.arxiv_2301_02178.sumNumber_pathGraph_of_le_one`,
  `Papers.arxiv_2301_02178.fiboScheme_le_add_mul_goldenRatio_pow`,
  `Papers.arxiv_2301_02178.isSumLabeling_pathGraph_fiboScheme`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2301.02178`):
-  (Section 1, Figure 1, lines 129–206):
  `not_isSumGraph_fig1a`, `not_isSumLabeling_fig1b`, `isSumLabeling_fig1c`, `sumNumber_c3`.
- Section 1–2 Smyth `K_n` linear-range remark (lines 194–195, 269–273): `smythCompleteLabel`,
  `isSumLabeling_smythCompleteLabel`, `sumRangeNumber_completeGraph_le`.
-  (Proposition 1, lines 275–280):
  `sumRangeNumber_ge_of_hasNoIsolatedVertices`, `sumRangeNumber_ge_of_isRegularOfDegree`.
-  and Section 3.1 (Figure 3, lines 282–410): `expMatchingLabel`,
  `isSumLabeling_expMatchingLabel`, `ulamEdgeSeq`, `ulamEdgeSeq_even`, `ulamEdgeSeq_odd`,
  `labelingRange_expMatchingLabel`, `labelingRange_expMatchingLabel_theta_sqrt_two`,
  `isSumLabeling_fig3a_matching_eight`, `isSumLabeling_fig3b_matching_eight`,
  `exists_iso_matchingGraph_of_isRegularOfDegree_one`,
  `sumNumber_eq_one_of_isRegularOfDegree_one`,
  `sumRangeNumber_bounds_of_isRegularOfDegree_one`.
-  and unlabelled Lemma 1 (Section 3.2, lines 421–443):
  `isSumLabeling_pathGraph_sum_bot_one`, `sumNumber_pathGraph`, `sumNumber_pathGraph_of_le_one`,
  `fiboScheme_le_add_mul_goldenRatio_pow`, `isSumLabeling_pathGraph_fiboScheme`.

## Formalization Notes

None.
-/

public section

open SimpleGraph PaperLib.SimpleGraph
open scoped Finset

namespace Papers.arxiv_2301_02178

/-! ### 1. Introductory Triangle Examples (Figure 1) -/

section IntroExamples

/-- The triangle graph `cycleGraph 3` without isolated vertices is not a sum graph. -/
theorem not_isSumGraph_fig1a : ¬ IsSumGraph (cycleGraph 3) :=
  not_isSumGraph_cycleGraph_three

/-- Labelling `cycleGraph 3` by `(1, 3, 2)` and two isolated vertices by `(5, 4)` is not a valid
sum labelling because `1 + 4 = 5` creates a spurious edge to an isolated vertex. -/
theorem not_isSumLabeling_fig1b :
    ¬ IsSumLabeling (cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin 2)))
      (Sum.elim ![1, 3, 2] ![5, 4]) := by
  intro h
  have hsum : (Sum.elim ![1, 3, 2] ![5, 4] : Fin 3 ⊕ Fin 2 → ℕ) (.inl 0) +
      (Sum.elim ![1, 3, 2] ![5, 4]) (.inr 1) =
      (Sum.elim ![1, 3, 2] ![5, 4]) (.inr 0) := by decide
  exact (isSumLabeling_sum_bot_iff.mp h).2.2.2.1 0 1 (.inr 0) hsum

/-- Labelling `cycleGraph 3` by `(1, 4, 3)` and two isolated vertices by `(7, 5)` is a valid sum
labelling of `cycleGraph 3 ⊕g ⊥₂`. -/
theorem isSumLabeling_fig1c :
    IsSumLabeling (cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin 2)))
      (Sum.elim ![1, 4, 3] ![7, 5]) :=
  isSumLabeling_cycleGraph_three_sum_bot_two

/-- The triangle `cycleGraph 3` has sum number `2`. -/
theorem sumNumber_c3 : sumNumber (cycleGraph 3) = 2 :=
  sumNumber_cycleGraph_three

end IntroExamples

/-! ### 2. Smyth's Linear-Range `K_n` Construction and Sum Range Lower Bound -/

section RangeLowerBound

/-- Smyth's `(2n - 3)`-isolate vertex labelling of `K_n` (`n ≥ 4`), assigning `1 + 4 * i` to
clique vertices `i : Fin n` and `6 + 4 * j` to isolated vertices `j : Fin (2 * n - 3)`. -/
@[expose]
def smythCompleteLabel (n : ℕ) : Fin n ⊕ Fin (2 * n - 3) → ℕ
  | .inl i => 1 + 4 * i.val
  | .inr j => 6 + 4 * j.val

@[simp]
theorem smythCompleteLabel_inl (n : ℕ) (i : Fin n) :
    smythCompleteLabel n (.inl i) = 1 + 4 * i.val := rfl

@[simp]
theorem smythCompleteLabel_inr (n : ℕ) (j : Fin (2 * n - 3)) :
    smythCompleteLabel n (.inr j) = 6 + 4 * j.val := rfl

/-- For every `n ≥ 4`, `smythCompleteLabel n` is a valid `(2n - 3)`-isolate sum labelling of the
complete graph `⊤ : SimpleGraph (Fin n)` with exact range `8n - 11`. -/
theorem isSumLabeling_smythCompleteLabel {n : ℕ} (hn : 4 ≤ n) :
    IsSumLabeling ((⊤ : SimpleGraph (Fin n)) ⊕g (⊥ : SimpleGraph (Fin (2 * n - 3))))
      (smythCompleteLabel n) ∧
    labelingRange (smythCompleteLabel n) = 8 * n - 11 := by
  have his : IsSumLabeling ((⊤ : SimpleGraph (Fin n)) ⊕g (⊥ : SimpleGraph (Fin (2 * n - 3))))
      (smythCompleteLabel n) := by
    refine isSumLabeling_sum_bot_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro (i | j) <;> simp
    · rintro (i | j) (i' | j') heq <;> simp at heq
      · exact congrArg Sum.inl (Fin.ext (by omega))
      · omega
      · omega
      · exact congrArg Sum.inr (Fin.ext (by omega))
    · intro u v huv
      have hval : u.val ≠ v.val := Fin.val_ne_of_ne huv
      rw [top_adj]
      refine ⟨fun _ ↦ ⟨Sum.inr ⟨u.val + v.val - 1, by omega⟩, ?_⟩, fun _ ↦ huv⟩
      simp only [smythCompleteLabel_inl, smythCompleteLabel_inr]
      omega
    · rintro u j (w | k) hz <;> simp at hz <;> omega
    · rintro i j _ (w | k) hz <;> simp at hz <;> omega
  refine ⟨his, ?_⟩
  have : Nonempty (Fin n ⊕ Fin (2 * n - 3)) := ⟨.inl ⟨0, by omega⟩⟩
  have hrange : labelingRange (smythCompleteLabel n) =
      smythCompleteLabel n (.inr ⟨2 * n - 4, by omega⟩) -
        smythCompleteLabel n (.inl ⟨0, by omega⟩) := by
    refine labelingRange_eq_sub (fun x ↦ ?_) (fun x ↦ ?_)
    · rcases x with i | j
      · simp
      · simp; omega
    · rcases x with i | j <;> simp <;> omega
  rw [hrange]
  simp only [smythCompleteLabel_inr, smythCompleteLabel_inl]
  omega

/-- For `n ≥ 4`, the complete graph `⊤ : SimpleGraph (Fin n)` satisfies
`r_σ(K_n) ≤ 8n - 11`. -/
theorem sumRangeNumber_completeGraph_le {n : ℕ} (hn : 4 ≤ n) :
    sumRangeNumber (⊤ : SimpleGraph (Fin n)) ≤ 8 * n - 11 := by
  obtain ⟨his, hr⟩ := isSumLabeling_smythCompleteLabel hn
  exact hr ▸ sumRangeNumber_le his

/-- For any finite simple graph `G` without isolated vertices on `|V|` vertices with maximum
degree `Δ` and minimum degree `δ`, the sum range number satisfies
`2 * |V| - (Δ - δ) - 2 ≤ G.sumRangeNumber`. -/
theorem sumRangeNumber_ge_of_hasNoIsolatedVertices {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.HasNoIsolatedVertices) :
    2 * Fintype.card V - (G.maxDegree - G.minDegree) - 2 ≤ sumRangeNumber G :=
  two_mul_card_sub_le_sumRangeNumber hG

/-- If `G` is a finite regular graph of degree `d ≥ 1`, then
`2 * |V| - 2 ≤ G.sumRangeNumber`. -/
theorem sumRangeNumber_ge_of_isRegularOfDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) :
    2 * Fintype.card V - 2 ≤ sumRangeNumber G := by
  by_cases hV : Nonempty V
  · have hnoiso : G.HasNoIsolatedVertices := fun v ↦ by
      have hpos : 0 < G.degree v := by rw [hreg v]; exact hd
      exact (G.degree_pos_iff_exists_adj v).mp hpos
    have hbound := two_mul_card_sub_le_sumRangeNumber hnoiso
    rw [hreg.maxDegree_eq, hreg.minDegree_eq, Nat.sub_self, Nat.sub_zero] at hbound
    exact hbound
  · rw [not_nonempty_iff] at hV
    simp [Fintype.card_eq_zero]

end RangeLowerBound

/-! ### 3. `1`-Regular Graphs: Exponential and Linear Sum-Labelling Schemes -/

section OneRegular

/-- Closed-form exponential sum labelling `(2, 3), (5, 6), (11, 12), ...` of `matchingGraph m ⊕g ⊥₁`
assigning `3 * 2^i - 1` and `3 * 2^i` to the `i`-th edge and `3 * 2^m - 1` to the isolate. -/
@[expose]
def expMatchingLabel (m : ℕ) : (Fin m × Fin 2) ⊕ Fin 1 → ℕ
  | .inl (i, a) => if a = 0 then 3 * 2 ^ i.val - 1 else 3 * 2 ^ i.val
  | .inr _ => 3 * 2 ^ m - 1

@[simp]
theorem expMatchingLabel_inl (m : ℕ) (i : Fin m) (a : Fin 2) :
    expMatchingLabel m (.inl (i, a)) = if a = 0 then 3 * 2 ^ i.val - 1 else 3 * 2 ^ i.val := rfl

@[simp]
theorem expMatchingLabel_inr (m : ℕ) (z : Fin 1) :
    expMatchingLabel m (.inr z) = 3 * 2 ^ m - 1 := rfl

private lemma two_pow_add_two_pow_ne_two_pow {i j k : ℕ} (hij : i ≠ j) :
    2 ^ i + 2 ^ j ≠ 2 ^ k := by
  wlog hlt : i < j
  · have hgt : j < i := lt_of_le_of_ne (Nat.le_of_not_lt hlt) hij.symm
    rw [add_comm]
    exact this hij.symm hgt
  intro heq
  have h1 : 2 ^ j < 2 ^ k := by
    have : 2 ^ j < 2 ^ i + 2 ^ j := Nat.lt_add_of_pos_left (Nat.two_pow_pos i)
    omega
  have hjk : j < k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h1
  have h2 : 2 ^ k < 2 ^ (j + 1) := by
    have hp : 2 ^ i < 2 ^ j := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hlt
    rw [Nat.pow_succ, Nat.mul_two]
    omega
  have hkj1 : k < j + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2
  omega

private lemma two_pow_add_two_pow_eq_two_pow_iff {i j k : ℕ} :
    2 ^ i + 2 ^ j = 2 ^ k ↔ i = j ∧ k = i + 1 := by
  constructor
  · intro heq
    by_cases hij : i = j
    · subst hij
      have heq' : 2 ^ (i + 1) = 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]; omega
      exact ⟨rfl, ((Nat.pow_right_injective (by decide : 2 ≤ 2)) heq').symm⟩
    · exact absurd heq (two_pow_add_two_pow_ne_two_pow hij)
  · rintro ⟨rfl, rfl⟩
    rw [Nat.pow_succ, Nat.mul_two]

private lemma fin2_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by omega

private lemma expMatchingLabel_inl_zero (m : ℕ) (i : Fin m) :
    expMatchingLabel m (.inl (i, 0)) = 3 * 2 ^ i.val - 1 := rfl

private lemma expMatchingLabel_inl_one (m : ℕ) (i : Fin m) :
    expMatchingLabel m (.inl (i, 1)) = 3 * 2 ^ i.val := rfl

/-- For every `m : ℕ`, `expMatchingLabel m` is a valid `1`-isolate sum labelling of
`matchingGraph m`. -/
theorem isSumLabeling_expMatchingLabel (m : ℕ) :
    IsSumLabeling (matchingGraph m ⊕g (⊥ : SimpleGraph (Fin 1))) (expMatchingLabel m) := by
  have hpow : ∀ n : ℕ, 1 ≤ 2 ^ n := fun _ ↦ Nat.one_le_two_pow
  have hmod0 : ∀ n : ℕ, (3 * 2 ^ n) % 3 = 0 := fun _ ↦ by omega
  have hmod2 : ∀ n : ℕ, (3 * 2 ^ n - 1) % 3 = 2 := fun n ↦ by
    have := hpow n
    omega
  have hexp_inj : ∀ r s : ℕ, 3 * 2 ^ r - 1 = 3 * 2 ^ s - 1 → r = s := fun r s heq ↦ by
    have hr := hpow r; have hs := hpow s
    have h2eq : 2 ^ r = 2 ^ s := by omega
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) h2eq
  have hexp_inj' : ∀ r s : ℕ, 3 * 2 ^ r = 3 * 2 ^ s → r = s := fun r s heq ↦
    Nat.pow_right_injective (by decide : 2 ≤ 2) (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) heq)
  refine isSumLabeling_sum_bot_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro (⟨i, a⟩ | _)
    · rcases fin2_zero_or_one a with rfl | rfl
      · have := hpow i.val; simp only [expMatchingLabel_inl_zero]; omega
      · have := hpow i.val; simp only [expMatchingLabel_inl_one]; omega
    · have := hpow m; simp only [expMatchingLabel_inr]; omega
  · rintro (⟨i, a⟩ | _) (⟨j, b⟩ | _) heq
    · rcases fin2_zero_or_one a with rfl | rfl <;>
        rcases fin2_zero_or_one b with rfl | rfl <;>
        simp only [expMatchingLabel_inl_zero, expMatchingLabel_inl_one] at heq
      · exact congrArg Sum.inl (Prod.ext (Fin.ext (hexp_inj _ _ heq)) rfl)
      · have hm := congrArg (· % 3) heq; rw [hmod2, hmod0] at hm; omega
      · have hm := congrArg (· % 3) heq; rw [hmod0, hmod2] at hm; omega
      · exact congrArg Sum.inl (Prod.ext (Fin.ext (hexp_inj' _ _ heq)) rfl)
    · rcases fin2_zero_or_one a with rfl | rfl <;>
        simp only [expMatchingLabel_inl_zero, expMatchingLabel_inl_one,
          expMatchingLabel_inr] at heq
      · have : i.val = m := hexp_inj _ _ heq
        exact absurd i.isLt (by omega)
      · have hm := congrArg (· % 3) heq; rw [hmod0, hmod2] at hm; omega
    · rcases fin2_zero_or_one b with rfl | rfl <;>
        simp only [expMatchingLabel_inl_zero, expMatchingLabel_inl_one,
          expMatchingLabel_inr] at heq
      · have : m = j.val := hexp_inj _ _ heq
        exact absurd j.isLt (by omega)
      · have hm := congrArg (· % 3) heq; rw [hmod2, hmod0] at hm; omega
    · exact congrArg Sum.inr (Subsingleton.elim _ _)
  · rintro ⟨i, a⟩ ⟨j, b⟩ huv
    constructor
    · intro hadj
      obtain ⟨rfl, hab⟩ := hadj
      have hsum : expMatchingLabel m (.inl (i, a)) + expMatchingLabel m (.inl (i, b)) =
          3 * 2 ^ (i.val + 1) - 1 := by
        have := hpow i.val
        rcases fin2_zero_or_one a with rfl | rfl <;>
          rcases fin2_zero_or_one b with rfl | rfl <;>
          simp only [expMatchingLabel_inl_zero, expMatchingLabel_inl_one]
        · exact absurd rfl hab
        · rw [Nat.pow_succ]; omega
        · rw [Nat.pow_succ]; omega
        · exact absurd rfl hab
      by_cases hi1 : i.val + 1 = m
      · refine ⟨.inr 0, ?_⟩
        rw [hsum, expMatchingLabel_inr, hi1]
      · refine ⟨.inl (⟨i.val + 1, by omega⟩, 0), ?_⟩
        rw [hsum, expMatchingLabel_inl_zero]
    · rintro ⟨⟨k, c⟩ | _, hz⟩
      · rcases fin2_zero_or_one a with rfl | rfl <;>
          rcases fin2_zero_or_one b with rfl | rfl <;>
          rcases fin2_zero_or_one c with rfl | rfl <;>
          simp only [expMatchingLabel_inl_zero, expMatchingLabel_inl_one] at hz
        · have hm := congrArg (· % 3) hz
          rw [Nat.add_mod, hmod2, hmod2, hmod2] at hm; omega
        · have hm := congrArg (· % 3) hz
          rw [Nat.add_mod, hmod2, hmod2, hmod0] at hm; omega
        · have h1 := hpow i.val; have h2 := hpow j.val; have h3 := hpow k.val
          have h2eq : 2 ^ i.val + 2 ^ j.val = 2 ^ k.val := by omega
          have ⟨hij, _⟩ := two_pow_add_two_pow_eq_two_pow_iff.mp h2eq
          exact ⟨Fin.ext hij, Fin.zero_ne_one⟩
        · have hm := congrArg (· % 3) hz
          rw [Nat.add_mod, hmod2, hmod0, hmod0] at hm; omega
        · have h1 := hpow i.val; have h2 := hpow j.val; have h3 := hpow k.val
          have h2eq : 2 ^ i.val + 2 ^ j.val = 2 ^ k.val := by omega
          have ⟨hij, _⟩ := two_pow_add_two_pow_eq_two_pow_iff.mp h2eq
          exact ⟨Fin.ext hij, Fin.zero_ne_one.symm⟩
        · have hm := congrArg (· % 3) hz
          rw [Nat.add_mod, hmod0, hmod2, hmod0] at hm; omega
        · have hm := congrArg (· % 3) hz
          rw [Nat.add_mod, hmod0, hmod0, hmod2] at hm; omega
        · have h2eq : 2 ^ i.val + 2 ^ j.val = 2 ^ k.val := by omega
          have ⟨hij, _⟩ := two_pow_add_two_pow_eq_two_pow_iff.mp h2eq
          exact absurd (Fin.ext hij) (fun hi ↦ huv (Prod.ext hi rfl))
      · rcases fin2_zero_or_one a with rfl | rfl <;>
          rcases fin2_zero_or_one b with rfl | rfl <;>
          simp only [expMatchingLabel_inl_zero, expMatchingLabel_inl_one,
            expMatchingLabel_inr] at hz
        · have hm := congrArg (· % 3) hz
          rw [Nat.add_mod, hmod2, hmod2, hmod2] at hm; omega
        · have h1 := hpow i.val; have h3 := hpow m
          have h2eq : 2 ^ i.val + 2 ^ j.val = 2 ^ m := by omega
          have ⟨hij, _⟩ := two_pow_add_two_pow_eq_two_pow_iff.mp h2eq
          exact ⟨Fin.ext hij, Fin.zero_ne_one⟩
        · have h2 := hpow j.val; have h3 := hpow m
          have h2eq : 2 ^ i.val + 2 ^ j.val = 2 ^ m := by omega
          have ⟨hij, _⟩ := two_pow_add_two_pow_eq_two_pow_iff.mp h2eq
          exact ⟨Fin.ext hij, Fin.zero_ne_one.symm⟩
        · have hm := congrArg (· % 3) hz
          rw [Nat.add_mod, hmod0, hmod0, hmod2] at hm; omega
  · rintro ⟨i, a⟩ r z hz
    have hlt : ∀ n < m, 3 * 2 ^ n ≤ 3 * 2 ^ m - 1 := fun n hn ↦ by
      have hpow_lt : 2 ^ (n + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) hn
      rw [Nat.pow_succ, Nat.mul_two] at hpow_lt
      have := hpow n
      omega
    have hlt_z : expMatchingLabel m z ≤ 3 * 2 ^ m - 1 := by
      rcases z with ⟨k, c⟩ | _
      · rcases fin2_zero_or_one c with rfl | rfl <;>
          simp only [expMatchingLabel_inl_zero, expMatchingLabel_inl_one]
        · have := hlt k.val k.isLt; omega
        · exact hlt k.val k.isLt
      · simp only [expMatchingLabel_inr, le_refl]
    have hi : 0 < expMatchingLabel m (.inl (i, a)) := by
      have := hpow i.val
      rcases fin2_zero_or_one a with rfl | rfl <;>
        simp only [expMatchingLabel_inl_zero, expMatchingLabel_inl_one] <;> omega
    rw [Subsingleton.elim r 0, expMatchingLabel_inr] at hz
    omega
  · intro i j hij _
    exact absurd (Subsingleton.elim i j) hij

/-- The Ulam-like recursive exponential sequence defined by `ulamEdgeSeq 0 = 1`,
`ulamEdgeSeq 1 = 2`, `ulamEdgeSeq n = ulamEdgeSeq (n - 1) + 1` for even `n ≥ 2`, and
`ulamEdgeSeq n = ulamEdgeSeq (n - 2) + ulamEdgeSeq (n - 1)` for odd `n ≥ 3`. -/
@[expose]
def ulamEdgeSeq : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | n + 2 =>
      if (n + 2) % 2 = 0 then ulamEdgeSeq (n + 1) + 1 else ulamEdgeSeq n + ulamEdgeSeq (n + 1)

@[simp]
theorem ulamEdgeSeq_zero : ulamEdgeSeq 0 = 1 := rfl

@[simp]
theorem ulamEdgeSeq_one : ulamEdgeSeq 1 = 2 := rfl

private lemma ulamEdgeSeq_pair (k : ℕ) :
    ulamEdgeSeq (2 * k + 1) = 3 * 2 ^ k - 1 ∧ ulamEdgeSeq (2 * (k + 1)) = 3 * 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hodd : ulamEdgeSeq (2 * (k + 1) + 1) =
        ulamEdgeSeq (2 * k + 1) + ulamEdgeSeq (2 * (k + 1)) := by
      have hidx : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      have hidx' : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      have hmod : ((2 * k + 1) + 2) % 2 = 1 := by omega
      rw [hidx, ulamEdgeSeq]
      simp [hmod, hidx']
    have heven : ulamEdgeSeq (2 * (k + 2)) = ulamEdgeSeq (2 * (k + 1) + 1) + 1 := by
      have hidx : 2 * (k + 2) = (2 * k + 2) + 2 := by omega
      have hidx' : 2 * k + 2 + 1 = 2 * (k + 1) + 1 := by omega
      have hmod : ((2 * k + 2) + 2) % 2 = 0 := by omega
      rw [hidx, ulamEdgeSeq]
      simp [hmod, hidx']
    have hodd_val : ulamEdgeSeq (2 * (k + 1) + 1) = 3 * 2 ^ (k + 1) - 1 := by
      rw [hodd, ih.1, ih.2, Nat.pow_succ]
      omega
    refine ⟨hodd_val, ?_⟩
    have hp1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    rw [heven, hodd_val]
    omega

/-- Closed form of `ulamEdgeSeq` at positive even indices: `ulamEdgeSeq (2 * k) = 3 * 2^(k - 1)`
for `1 ≤ k`. -/
theorem ulamEdgeSeq_even {k : ℕ} (hk : 1 ≤ k) :
    ulamEdgeSeq (2 * k) = 3 * 2 ^ (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simpa using (ulamEdgeSeq_pair m).2

/-- Closed form of `ulamEdgeSeq` at odd indices: `ulamEdgeSeq (2 * k + 1) = 3 * 2^k - 1`. -/
theorem ulamEdgeSeq_odd (k : ℕ) :
    ulamEdgeSeq (2 * k + 1) = 3 * 2 ^ k - 1 :=
  (ulamEdgeSeq_pair k).1

/-- Exact range `3 * 2^m - 3` of the exponential matching sum labelling `expMatchingLabel m` on
`m ≥ 1` disjoint edges (`2m` vertices). -/
theorem labelingRange_expMatchingLabel {m : ℕ} (hm : 1 ≤ m) :
    labelingRange (expMatchingLabel m) = 3 * 2 ^ m - 3 := by
  have : Nonempty ((Fin m × Fin 2) ⊕ Fin 1) := ⟨.inr 0⟩
  have hpow : ∀ r : ℕ, 1 ≤ 2 ^ r := fun _ ↦ Nat.one_le_two_pow
  have hrange : labelingRange (expMatchingLabel m) =
      expMatchingLabel m (.inr 0) - expMatchingLabel m (.inl (⟨0, hm⟩, 0)) := by
    refine labelingRange_eq_sub (fun x ↦ ?_) (fun x ↦ ?_)
    · change 2 ≤ expMatchingLabel m x
      rcases x with ⟨i, a⟩ | z
      · have hi := hpow i.val
        rcases fin2_zero_or_one a with rfl | rfl <;>
          simp only [expMatchingLabel_inl_zero, expMatchingLabel_inl_one] <;> omega
      · simp only [expMatchingLabel_inr]; have := hpow m; omega
    · simp only [expMatchingLabel_inr]
      rcases x with ⟨i, a⟩ | z
      · have hle : 2 ^ (i.val + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) i.isLt
        rw [Nat.pow_succ] at hle
        have hi := hpow i.val
        rcases fin2_zero_or_one a with rfl | rfl <;>
          simp only [expMatchingLabel_inl_zero, expMatchingLabel_inl_one] <;> omega
      · simp only [expMatchingLabel_inr, le_refl]
  rw [hrange, expMatchingLabel_inr, expMatchingLabel_inl_zero, pow_zero]
  have hm2 : 2 ≤ 2 ^ m := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hm
  omega

/-- Explicit `Θ((√2)^(2m))` bounds for `labelingRange (expMatchingLabel m)` when `1 ≤ m`:
`(3 / 2) * (√2)^(2m) ≤ labelingRange (expMatchingLabel m) ≤ 3 * (√2)^(2m)`. -/
theorem labelingRange_expMatchingLabel_theta_sqrt_two {m : ℕ} (hm : 1 ≤ m) :
    (3 / 2 : ℝ) * (Real.sqrt 2) ^ (2 * m) ≤ (labelingRange (expMatchingLabel m) : ℝ) ∧
      (labelingRange (expMatchingLabel m) : ℝ) ≤ 3 * (Real.sqrt 2) ^ (2 * m) := by
  rw [labelingRange_expMatchingLabel hm]
  have hsqrt : (Real.sqrt 2) ^ (2 * m) = (2 : ℝ) ^ m := by
    rw [pow_mul, Real.sq_sqrt (by norm_num)]
  rw [hsqrt]
  have hm2 : (2 : ℕ) ≤ 2 ^ m := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hm
  have hge3 : 3 ≤ 3 * 2 ^ m := by omega
  rw [Nat.cast_sub hge3]
  push_cast
  have hm2R : (2 : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hm2
  constructor <;> linarith

/-- On `m = 8` disjoint edges (`16` vertices), the exponential scheme `expMatchingLabel 8` has
isolate label `767`, range `765`, and is a valid `1`-isolate sum labelling. -/
theorem isSumLabeling_fig3a_matching_eight :
    IsSumLabeling (matchingGraph 8 ⊕g (⊥ : SimpleGraph (Fin 1))) (expMatchingLabel 8) ∧
    expMatchingLabel 8 (.inr 0) = 767 ∧
    labelingRange (expMatchingLabel 8) = 765 :=
  ⟨isSumLabeling_expMatchingLabel 8, by decide,
    by rw [labelingRange_expMatchingLabel (by decide)]; decide⟩

private lemma apMatchingLabel_inl_zero (x y d m : ℕ) (i : Fin m) :
    apMatchingLabel x y d m (.inl (i, 0)) = x + i.val * d := rfl

private lemma apMatchingLabel_inl_one (x y d m : ℕ) (i : Fin m) :
    apMatchingLabel x y d m (.inl (i, 1)) = y - i.val * d := rfl

private lemma apMatchingLabel_inr_zero (x y d m : ℕ) :
    apMatchingLabel x y d m (.inr 0) = x + y := rfl

/-- On `m = 8` disjoint edges (`16` vertices), the arithmetic-progression scheme
`apMatchingLabel 16 31 1 8` with vertex labels `{16, ..., 31}` and isolate label `47` is a valid
`1`-isolate sum labelling of range `31`. -/
theorem isSumLabeling_fig3b_matching_eight :
    IsSumLabeling (matchingGraph 8 ⊕g (⊥ : SimpleGraph (Fin 1))) (apMatchingLabel 16 31 1 8) ∧
    apMatchingLabel 16 31 1 8 (.inr 0) = 47 ∧
    labelingRange (apMatchingLabel 16 31 1 8) = 31 := by
  refine ⟨isSumLabeling_apMatchingLabel (by decide) (by decide) (by decide)
    (by decide) (by decide), rfl, ?_⟩
  have hrange : labelingRange (apMatchingLabel 16 31 1 8) =
      apMatchingLabel 16 31 1 8 (.inr 0) - apMatchingLabel 16 31 1 8 (.inl (0, 0)) := by
    refine labelingRange_eq_sub (fun x ↦ ?_) (fun x ↦ ?_)
    · rw [apMatchingLabel_inl_zero]
      rcases x with ⟨i, a⟩ | z
      · have hi := i.isLt
        rcases fin2_zero_or_one a with rfl | rfl
        · rw [apMatchingLabel_inl_zero]; omega
        · rw [apMatchingLabel_inl_one]; omega
      · rw [Subsingleton.elim z 0, apMatchingLabel_inr_zero]; omega
    · rw [apMatchingLabel_inr_zero]
      rcases x with ⟨i, a⟩ | z
      · have hi := i.isLt
        rcases fin2_zero_or_one a with rfl | rfl
        · rw [apMatchingLabel_inl_zero]; omega
        · rw [apMatchingLabel_inl_one]; omega
      · rw [Subsingleton.elim z 0, apMatchingLabel_inr_zero]
  rw [hrange, apMatchingLabel_inr_zero, apMatchingLabel_inl_zero]
  decide

private lemma exists_iso_matchingGraph_aux :
    ∀ n : ℕ, ∀ {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj],
      Fintype.card V = n → G.IsRegularOfDegree 1 →
      ∃ m : ℕ, n = 2 * m ∧ Nonempty (G ≃g matchingGraph m)
  | 0, V, _, G, _, hcard, _ => by
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    refine ⟨0, rfl, ⟨⟨Equiv.equivOfIsEmpty V (Fin 0 × Fin 2), fun {u} ↦ isEmptyElim u⟩⟩⟩
  | 1, V, _, G, _, hcard, hreg => by
    obtain ⟨u⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hdeg : G.degree u = 1 := hreg u
    obtain ⟨v, huv⟩ := (G.degree_pos_iff_exists_adj u).mp (by omega)
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact absurd (Subsingleton.elim u v) huv.ne
  | n + 2, V, _, G, _, hcard, hreg => by
    classical
    obtain ⟨u⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v, hv_mem⟩ := Finset.card_eq_one.mp (hreg u)
    have huv : G.Adj u v := (G.mem_neighborFinset u v).mp (hv_mem ▸ Finset.mem_singleton_self v)
    have hu_only : ∀ w : V, G.Adj u w ↔ w = v := fun w ↦ by
      rw [← G.mem_neighborFinset u w, hv_mem, Finset.mem_singleton]
    obtain ⟨u', hu'_mem⟩ := Finset.card_eq_one.mp (hreg v)
    have hvu_mem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr huv.symm
    rw [hu'_mem, Finset.mem_singleton] at hvu_mem
    subst hvu_mem
    have hv_only : ∀ w : V, G.Adj v w ↔ w = u := fun w ↦ by
      rw [← G.mem_neighborFinset v w, hu'_mem, Finset.mem_singleton]
    let Rest := {w : V // w ≠ u ∧ w ≠ v}
    let G' : SimpleGraph Rest := G.induce {w : V | w ≠ u ∧ w ≠ v}
    have hcard_rest : Fintype.card Rest = n := by
      let s : Finset V := {u, v}
      have hs : s.card = 2 := Finset.card_pair huv.ne
      have heq : Rest ≃ {w : V // w ∉ s} :=
        ⟨fun ⟨w, h1, h2⟩ ↦ ⟨w, by simp [s, h1, h2]⟩,
         fun ⟨w, hw⟩ ↦ ⟨w, by simp_all [s]⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [Fintype.card_congr heq, Fintype.card_subtype_compl, Fintype.card_coe, hcard, hs]
      omega
    have hreg' : G'.IsRegularOfDegree 1 := fun ⟨w, hwu, hwv⟩ ↦ by
      obtain ⟨z, hz_mem⟩ := Finset.card_eq_one.mp (hreg w)
      have hwz : G.Adj w z := (G.mem_neighborFinset w z).mp (hz_mem ▸ Finset.mem_singleton_self z)
      have hzu : z ≠ u := fun h ↦ hwv (by subst h; exact (hu_only w).mp hwz.symm)
      have hzv : z ≠ v := fun h ↦ hwu (by subst h; exact (hv_only w).mp hwz.symm)
      rw [← G'.card_neighborFinset_eq_degree, Finset.card_eq_one]
      refine ⟨⟨z, hzu, hzv⟩, Finset.ext fun ⟨x, hxu, hxv⟩ ↦ ?_⟩
      simp only [G', mem_neighborFinset, comap_adj, Function.Embedding.coe_subtype,
        Finset.mem_singleton]
      rw [← G.mem_neighborFinset w x, hz_mem, Finset.mem_singleton]
      exact ⟨fun h ↦ Subtype.ext h, congrArg Subtype.val⟩
    obtain ⟨m', rfl, ⟨isoRest⟩⟩ := exists_iso_matchingGraph_aux n hcard_rest hreg'
    refine ⟨m' + 1, by omega, ⟨?_⟩⟩
    let toFun : V → Fin (m' + 1) × Fin 2 := fun w ↦
      if h1 : w = u then (0, 0)
      else if h2 : w = v then (0, 1)
      else
        let p := isoRest ⟨w, h1, h2⟩
        (p.1.succ, p.2)
    let invFun : Fin (m' + 1) × Fin 2 → V := fun ⟨i, a⟩ ↦
      Fin.cases (if a = 0 then u else v) (fun j ↦ (isoRest.symm (j, a)).1) i
    refine
      { toEquiv :=
          { toFun := toFun
            invFun := invFun
            left_inv := fun w ↦ by
              by_cases h1 : w = u
              · rw [h1]; simp [toFun, invFun]
              · by_cases h2 : w = v
                · rw [h2]; simp [toFun, invFun, huv.ne.symm]
                · simp only [toFun, h1, h2, dite_false, invFun, Fin.cases_succ]
                  have heq : isoRest.symm (isoRest ⟨w, h1, h2⟩) = ⟨w, h1, h2⟩ :=
                    isoRest.symm_apply_apply _
                  exact congrArg Subtype.val heq
            right_inv := fun ⟨i, a⟩ ↦ by
              refine Fin.cases ?_ (fun j ↦ ?_) i
              · rcases fin2_zero_or_one a with rfl | rfl
                · simp [toFun, invFun]
                · simp [toFun, invFun, huv.ne.symm]
              · have hsub := (isoRest.symm (j, a)).2
                simp only [invFun, Fin.cases_succ, toFun, hsub.1, hsub.2, dite_false]
                have heq : isoRest (isoRest.symm (j, a)) = (j, a) :=
                  isoRest.apply_symm_apply _
                rw [Subtype.coe_eta, heq] }
        map_rel_iff' := fun {x y} ↦ by
          simp only [Equiv.coe_fn_mk, matchingGraph_adj]
          by_cases hx1 : x = u
          · rw [hx1]
            by_cases hy1 : y = u
            · rw [hy1]; simp [toFun]
            · by_cases hy2 : y = v
              · rw [hy2]; simp [toFun, huv.ne.symm, huv]
              · simp only [toFun, ↓reduceDIte, hy1, hy2, hu_only, iff_false, not_and]
                exact fun h _ ↦ absurd h.symm (Fin.succ_ne_zero _)
          · by_cases hx2 : x = v
            · rw [hx2]
              by_cases hy1 : y = u
              · rw [hy1]; simp [toFun, huv.ne.symm, huv.symm]
              · by_cases hy2 : y = v
                · rw [hy2]; simp [toFun, huv.ne.symm]
                · simp only [toFun, huv.ne.symm, ↓reduceDIte, hy1, hy2, hv_only, iff_false,
                    not_and]
                  exact fun h _ ↦ absurd h.symm (Fin.succ_ne_zero _)
            · by_cases hy1 : y = u
              · rw [hy1]
                simp only [toFun, hx1, hx2, dite_false, dite_true, Fin.succ_ne_zero, false_and,
                  false_iff]
                exact fun hadj ↦ hx2 ((hu_only x).mp hadj.symm)
              · by_cases hy2 : y = v
                · rw [hy2]
                  simp only [toFun, hx1, hx2, dite_false, huv.ne.symm, dite_true,
                    Fin.succ_ne_zero, false_and, false_iff]
                  exact fun hadj ↦ hx1 ((hv_only x).mp hadj.symm)
                · simp only [toFun, hx1, hx2, hy1, hy2, dite_false, Fin.succ_inj]
                  have hrel := isoRest.map_rel_iff (a := ⟨x, hx1, hx2⟩) (b := ⟨y, hy1, hy2⟩)
                  simpa [G', matchingGraph_adj] using hrel }

/-- Every finite `1`-regular graph `G` has even order `2m` and is isomorphic to
`matchingGraph m`. -/
theorem exists_iso_matchingGraph_of_isRegularOfDegree_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 1) :
    ∃ m : ℕ, Fintype.card V = 2 * m ∧ Nonempty (G ≃g matchingGraph m) :=
  exists_iso_matchingGraph_aux (Fintype.card V) rfl hreg

/-- Every finite nonempty `1`-regular graph has sum number `1`. -/
theorem sumNumber_eq_one_of_isRegularOfDegree_one {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 1) :
    sumNumber G = 1 := by
  obtain ⟨m, hcard, ⟨iso⟩⟩ := exists_iso_matchingGraph_of_isRegularOfDegree_one hreg
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have hm : 1 ≤ m := by omega
  exact (Iso.sumNumber_eq iso).trans (sumNumber_matchingGraph hm)

/-- Every finite nonempty `1`-regular graph `G` on `n = |V|` vertices satisfies
`2n - 2 ≤ G.sumRangeNumber ≤ 2n - 1`. -/
theorem sumRangeNumber_bounds_of_isRegularOfDegree_one {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 1) :
    2 * Fintype.card V - 2 ≤ sumRangeNumber G ∧ sumRangeNumber G ≤ 2 * Fintype.card V - 1 := by
  refine ⟨sumRangeNumber_ge_of_isRegularOfDegree hreg le_rfl, ?_⟩
  obtain ⟨m, hcard, ⟨iso⟩⟩ := exists_iso_matchingGraph_of_isRegularOfDegree_one hreg
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have hm : 1 ≤ m := by omega
  rw [Iso.sumRangeNumber_eq iso, hcard, show 2 * (2 * m) - 1 = 4 * m - 1 from by omega]
  exact sumRangeNumber_matchingGraph_le hm

end OneRegular

/-! ### 4. Fibonacci Path Scheme and Sum Number of Paths -/

section PathFiboScheme

/-- Generalized Fibonacci sum labelling of `pathGraph k ⊕g ⊥₁` for any `k : ℕ` and starting pair
`0 < a < b`. -/
theorem isSumLabeling_pathGraph_sum_bot_one {k a b : ℕ} (ha : 0 < a) (hab : a < b) :
    IsSumLabeling (pathGraph k ⊕g (⊥ : SimpleGraph (Fin 1)))
      (Sum.elim (fun i : Fin k ↦ sumFib a b i.val) (fun _ ↦ sumFib a b k)) := by
  have hmono := sumFib_strictMono ha hab
  have hpos := sumFib_pos ha (ha.trans hab)
  refine isSumLabeling_sum_bot_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro (i | _)
    · exact hpos i.val
    · exact hpos k
  · rintro (i | _) (j | _) heq
    · exact congrArg Sum.inl (Fin.ext (hmono.injective heq))
    · exact absurd heq (hmono i.isLt).ne
    · exact absurd heq.symm (hmono j.isLt).ne
    · exact congrArg Sum.inr (Subsingleton.elim _ _)
  · intro u v huv
    have hneq : u.val ≠ v.val := Fin.val_ne_of_ne huv
    constructor
    · intro hadj
      rw [pathGraph_adj] at hadj
      rcases hadj with h | h
      · have hsum : sumFib a b u.val + sumFib a b v.val = sumFib a b (v.val + 1) := by
          obtain ⟨m, hm⟩ : ∃ m, u.val = m := ⟨u.val, rfl⟩
          have hv : v.val = m + 1 := by omega
          rw [hm, hv, ← sumFib_add_two]
        by_cases hvk : v.val + 1 = k
        · exact ⟨.inr 0, by simp [hsum, hvk]⟩
        · exact ⟨.inl ⟨v.val + 1, by omega⟩, by simp [hsum]⟩
      · have hsum : sumFib a b u.val + sumFib a b v.val = sumFib a b (u.val + 1) := by
          obtain ⟨m, hm⟩ : ∃ m, v.val = m := ⟨v.val, rfl⟩
          have hu : u.val = m + 1 := by omega
          rw [hm, hu, add_comm, ← sumFib_add_two]
        by_cases huk : u.val + 1 = k
        · exact ⟨.inr 0, by simp [hsum, huk]⟩
        · exact ⟨.inl ⟨u.val + 1, by omega⟩, by simp [hsum]⟩
    · rintro ⟨w | _, hw⟩
      · rcases Nat.lt_or_gt_of_ne hneq with hlt | hlt
        · have hres := (sumFib_add_eq_iff ha hab hlt).mp hw
          rw [pathGraph_adj]; exact Or.inl hres.2
        · have hw' : sumFib a b v.val + sumFib a b u.val = sumFib a b w.val := by
            dsimp only [Sum.elim_inl] at hw; omega
          have hres := (sumFib_add_eq_iff ha hab hlt).mp hw'
          rw [pathGraph_adj]; exact Or.inr hres.2
      · rcases Nat.lt_or_gt_of_ne hneq with hlt | hlt
        · have hres := (sumFib_add_eq_iff ha hab hlt).mp hw
          rw [pathGraph_adj]; exact Or.inl hres.2
        · have hw' : sumFib a b v.val + sumFib a b u.val = sumFib a b k := by
            dsimp only [Sum.elim_inl, Sum.elim_inr] at hw; omega
          have hres := (sumFib_add_eq_iff ha hab hlt).mp hw'
          rw [pathGraph_adj]; exact Or.inr hres.2
  · intro u _ z hz
    have hlt : sumFib a b k < sumFib a b u.val + sumFib a b k :=
      Nat.lt_add_of_pos_left (hpos u.val)
    rcases z with w | _
    · have hw : sumFib a b w.val ≤ sumFib a b k := hmono.monotone w.isLt.le
      change sumFib a b u.val + sumFib a b k = sumFib a b w.val at hz
      omega
    · change sumFib a b u.val + sumFib a b k = sumFib a b k at hz
      omega
  · intro i j hij _
    exact absurd (Subsingleton.elim i j) hij

/-- Every path on `k ≥ 2` vertices has sum number `1`. -/
theorem sumNumber_pathGraph {k : ℕ} (hk : 2 ≤ k) : sumNumber (pathGraph k) = 1 := by
  apply le_antisymm
  · exact sumNumber_le_of_isSumLabeling
      (isSumLabeling_pathGraph_sum_bot_one (k := k) Nat.one_pos Nat.one_lt_two)
  · have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
    exact sumNumber_pos_of_hasNoIsolatedVertices (hasNoIsolatedVertices_pathGraph hk)

/-- Degenerate paths on at most `1` vertex have sum number `0`. -/
theorem sumNumber_pathGraph_of_le_one {k : ℕ} (hk : k ≤ 1) : sumNumber (pathGraph k) = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
  · exact sumNumber_bot_of_isEmpty _
  · rw [← Nat.le_zero]
    refine sumNumber_le_of_isSumLabeling (f := Sum.elim (fun _ ↦ 1) Fin.elim0) ?_
    refine isSumLabeling_sum_bot_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro (_ | i)
      · exact Nat.one_pos
      · exact i.elim0
    · rintro (u | i) (v | j) _
      · exact congrArg Sum.inl (Subsingleton.elim u v)
      · exact j.elim0
      · exact i.elim0
      · exact i.elim0
    · intro u v huv
      exact absurd (Subsingleton.elim u v) huv
    · intro _ i; exact i.elim0
    · intro i; exact i.elim0

/-- Golden-ratio upper bound `(fiboScheme x y n : ℝ) ≤ (x + y) * φ ^ (n - 1)` for all `n ≥ 1` and
`x, y : ℕ`. -/
theorem fiboScheme_le_add_mul_goldenRatio_pow (x y : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (fiboScheme x y n : ℝ) ≤ (x + y : ℝ) * Real.goldenRatio ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [fiboScheme_succ_eq_sumFib, Nat.add_sub_cancel]
  have hrec : ∀ k : ℕ, (sumFib x y k : ℝ) ≤ (x + y : ℝ) * Real.goldenRatio ^ k ∧
      (sumFib x y (k + 1) : ℝ) ≤ (x + y : ℝ) * Real.goldenRatio ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      simp only [zero_add, sumFib_zero, sumFib_one, pow_zero, mul_one, pow_one]
      have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
      have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y
      have hphi : (1 : ℝ) ≤ Real.goldenRatio := Real.one_lt_goldenRatio.le
      constructor
      · linarith
      · calc (y : ℝ) ≤ (x + y : ℝ) * 1 := by linarith
          _ ≤ (x + y : ℝ) * Real.goldenRatio := by gcongr
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [sumFib_add_two]
      push_cast
      have hsq : Real.goldenRatio ^ k + Real.goldenRatio ^ (k + 1) =
          Real.goldenRatio ^ (k + 2) := by
        have h1 := Real.goldenRatio_sq
        calc Real.goldenRatio ^ k + Real.goldenRatio ^ (k + 1)
            = Real.goldenRatio ^ k * (Real.goldenRatio + 1) := by rw [pow_succ]; ring
          _ = Real.goldenRatio ^ k * Real.goldenRatio ^ 2 := by rw [h1]
          _ = Real.goldenRatio ^ (k + 2) := by rw [← pow_add]
      calc (sumFib x y k : ℝ) + (sumFib x y (k + 1) : ℝ)
          ≤ (x + y : ℝ) * Real.goldenRatio ^ k + (x + y : ℝ) * Real.goldenRatio ^ (k + 1) :=
            add_le_add ih.1 ih.2
        _ = (x + y : ℝ) * (Real.goldenRatio ^ k + Real.goldenRatio ^ (k + 1)) := by ring
        _ = (x + y : ℝ) * Real.goldenRatio ^ (k + 2) := by rw [hsq]
  exact (hrec m).1

/-- For any starting pair `0 < x < y` and `n : ℕ`, `fiboScheme x y` labels the vertices of
`pathGraph n` by `fiboScheme x y 1, ..., fiboScheme x y n` and a single isolated vertex by
`fiboScheme x y (n + 1)` to form a valid sum labelling. -/
theorem isSumLabeling_pathGraph_fiboScheme {n x y : ℕ} (hx : 0 < x) (hxy : x < y) :
    IsSumLabeling (pathGraph n ⊕g (⊥ : SimpleGraph (Fin 1)))
      (Sum.elim (fun i : Fin n ↦ fiboScheme x y (i.val + 1))
        (fun _ ↦ fiboScheme x y (n + 1))) :=
  isSumLabeling_pathGraph_sum_bot_one hx hxy

end PathFiboScheme

end Papers.arxiv_2301_02178
