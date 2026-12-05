module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mukesh Kumar Nagar, Arbind Kumar Lal,
   Sivaramakrishnan Sivasubramanian, "Inequalities among two rowed immanants of the
   $q$-Laplacian of Trees and Odd height peaks in generalized Dyck paths", arXiv:2307.15985,
   https://arxiv.org/abs/2307.15985, DOI: https://doi.org/10.1080/10236198.2022.2035727.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2307_15985.Defs
public import Papers.arxiv_2307_15985.TrinomialRecurrence

import PaperLib.Combinatorics.SpectralGraph.GeneralizedTreeShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Errata and Genuine-Carrier Counterexamples for `arXiv:2307.15985`

This module formalizes genuine-carrier counterexamples and disproofs for all six compiled
discrepancies in `arXiv:2307.15985`:

1. `erratum_thm_two_row_imm_ineqs_counterexample` and `erratum_thm_two_row_imm_ineqs_false`:
   `thm:two_row_imm_ineqs` (`draft.tex:276-285`) reverses the inequality direction (`≤` instead
   of `≥`); on `SimpleGraph.starGraph (0 : Fin 5)` at `k = 2`, `q = 1`, we have
   $\overline{\mathrm{TwoRow\_imm}}_1(L_1(S_5)) = 6 > 24/5 =
   \overline{\mathrm{TwoRow\_imm}}_2(L_1(S_5))$.
2. `erratum_rem_more_general_ineq_counterexample` and
   `erratum_rem_more_general_ineq_ell_two_counterexample`: `rem:more_general_ineq`
   (`draft.tex:746-757`, `eqn:more_gen_ieq`) both reverses the inequality (`≥` vs `≤`, failing
   at `r = s = 1`, `ℓ = 3`, `k = 1`) and lacks lower/upper bounds on `ℓ` and `k` (even the
   reversed inequality fails at `r = s = 1`, `ℓ = 2`, `k = 1`).
3. `erratum_lem_ank_rec_1_diagonal_counterexample` and
   `erratum_lem_ank_rec_1_diagonal_forall`: `lem:ank:rec:1` part (1) (`TwoRow.tex:16-24`) fails
   on the diagonal `k = ℓ` for every `ℓ ≥ 3` under the zero-padded truncation `lastTable`.
4. `erratum_lem_ank_rec_2_counterexamples`: `lem:ank:rec:2` (`TwoRow.tex:93-98`) fails at
   `(ℓ, k) ∈ {(3, 1), (4, 3), (6, 5)}`.
5. `erratum_cor_ank_rec_counterexamples` and `erratum_cor_ank_rec_part2_counterexamples`:
   `cor:ank:rec` (`TwoRow.tex:127-136`) fails in both parts at `(ℓ, k) ∈ {(3, 1), (4, 3), (6, 5)}`
   (with `r = 1` in Part (2)).
6. `erratum_lem_murn_naka_based_recur_counterexample`: `lem:murn-naka-based-recur`
   (`draft.tex:484, 488-492`) lacks the hypothesis `2 * k ≤ n`, failing at `(n, k, i) = (5, 3, 0)`
   and `(3, 2, 0)`.

All results use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2307_15985

open scoped BigOperators

/-! ## 1. `thm:two_row_imm_ineqs` (`draft.tex:276-285`): Reversed Inequality -/

private lemma starGraph_five_mem_edgeSet_zero {e : Sym2 (Fin 5)}
    (he : e ∈ (SimpleGraph.starGraph (0 : Fin 5)).edgeSet) :
    (0 : Fin 5) ∈ e.toFinset := by
  induction e using Sym2.ind with | _ x y =>
  rw [SimpleGraph.mem_edgeSet, SimpleGraph.starGraph_adj] at he
  rw [Sym2.mem_toFinset, Sym2.mem_iff]
  exact he.2.imp Eq.symm Eq.symm

private lemma starGraph_five_edgeMatchings_eq_empty {j : ℕ} (hj : 2 ≤ j) :
    (SimpleGraph.starGraph (0 : Fin 5)).edgeMatchings j = ∅ := by
  ext M
  simp only [SimpleGraph.mem_edgeMatchings_iff, Finset.notMem_empty, iff_false]
  intro hM
  rw [SimpleGraph.isEdgeMatching_iff_card] at hM
  obtain ⟨hE, hdisj, hcard⟩ := hM
  have hlt : 1 < M.card := by omega
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp hlt
  have h01 : (0 : Fin 5) ∈ e₁.toFinset := starGraph_five_mem_edgeSet_zero (hE e₁ he₁)
  have h02 : (0 : Fin 5) ∈ e₂.toFinset := starGraph_five_mem_edgeSet_zero (hE e₂ he₂)
  exact Finset.disjoint_left.mp (hdisj he₁ he₂ hne) h01 h02

private lemma starGraph_five_matchingCoeffPoly_ge_two {j : ℕ} (hj : 2 ≤ j) :
    (SimpleGraph.starGraph (0 : Fin 5)).matchingCoeffPoly j = 0 := by
  rw [SimpleGraph.matchingCoeffPoly_def, starGraph_five_edgeMatchings_eq_empty hj,
    Finset.sum_empty, mul_zero]

private lemma starGraph_five_edgeMatchings_one_card :
    ((SimpleGraph.starGraph (0 : Fin 5)).edgeMatchings 1).card = 4 := by
  set T := SimpleGraph.starGraph (0 : Fin 5)
  rw [← SimpleGraph.edgeMatchingCount_eq_card_edgeMatchings]
  have h2 := SimpleGraph.two_mul_edgeMatchingCount_one T
  have hsum : ∑ v : Fin 5, T.degree v = 8 := by
    rw [← Finset.add_sum_erase Finset.univ (fun v : Fin 5 ↦ T.degree v) (Finset.mem_univ 0)]
    have h0 : T.degree 0 = 4 := by
      rw [SimpleGraph.degree_starGraph_center, Fintype.card_fin]
    have hrest : ∑ v ∈ Finset.univ.erase (0 : Fin 5), T.degree v = 4 := by
      have hcongr : ∑ v ∈ Finset.univ.erase (0 : Fin 5), T.degree v =
          ∑ _v ∈ Finset.univ.erase (0 : Fin 5), 1 :=
        Finset.sum_congr rfl fun v hv ↦
          SimpleGraph.degree_starGraph_of_ne_center (Finset.ne_of_mem_erase hv)
      rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]
    rw [h0, hrest]
  omega

private lemma starGraph_five_matchingCoeffPoly_one :
    (SimpleGraph.starGraph (0 : Fin 5)).matchingCoeffPoly 1 = 4 * Polynomial.X := by
  set T := SimpleGraph.starGraph (0 : Fin 5)
  rw [SimpleGraph.matchingCoeffPoly_def, pow_one]
  have hsum : (∑ M ∈ T.edgeMatchings 1,
      ∏ v ∈ Finset.univ \ M.biUnion Sym2.toFinset,
        (1 + Polynomial.C ((T.degree v : ℤ) - 1) * Polynomial.X)) = 4 := by
    have hterm : ∀ M ∈ T.edgeMatchings 1,
        (∏ v ∈ Finset.univ \ M.biUnion Sym2.toFinset,
          (1 + Polynomial.C ((T.degree v : ℤ) - 1) * Polynomial.X)) = 1 := by
      intro M hM
      rw [SimpleGraph.mem_edgeMatchings_iff, SimpleGraph.isEdgeMatching_iff_card] at hM
      obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hM.2.2
      have he0 : (0 : Fin 5) ∈ e.toFinset :=
        starGraph_five_mem_edgeSet_zero (hM.1 e (Finset.mem_singleton_self e))
      refine Finset.prod_eq_one fun v hv ↦ ?_
      rw [Finset.mem_sdiff, Finset.mem_biUnion] at hv
      have hv0 : v ≠ 0 := by
        rintro rfl
        exact hv.2 ⟨e, Finset.mem_singleton_self e, he0⟩
      rw [SimpleGraph.degree_starGraph_of_ne_center hv0]
      norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, starGraph_five_edgeMatchings_one_card]
    norm_num
  rw [hsum]
  ring

private lemma starGraph_five_qLaplacianPoly_zero :
    (SimpleGraph.starGraph (0 : Fin 5)).qLaplacianPoly 0 = 1 - Polynomial.X :=
  (SimpleGraph.isTree_starGraph (0 : Fin 5)).qLaplacianPoly_zero

private lemma starGraph_five_qLaplacianPoly_one :
    (SimpleGraph.starGraph (0 : Fin 5)).qLaplacianPoly 1 = 4 * Polynomial.X := by
  rw [SimpleGraph.qLaplacianPoly_def, Fintype.card_fin]
  have hIcc : (Finset.Icc 1 (5 / 2) : Finset ℕ) = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by omega), starGraph_five_matchingCoeffPoly_one,
    starGraph_five_matchingCoeffPoly_ge_two (le_refl 2)]
  simp

private lemma starGraph_five_qLaplacianPoly_two :
    (SimpleGraph.starGraph (0 : Fin 5)).qLaplacianPoly 2 = 0 := by
  rw [SimpleGraph.qLaplacianPoly_def, Fintype.card_fin]
  have hIcc : (Finset.Icc 2 (5 / 2) : Finset ℕ) = {2} := by decide
  rw [hIcc, Finset.sum_singleton, starGraph_five_matchingCoeffPoly_ge_two (le_refl 2), smul_zero]

private lemma twoRowAlpha_five_one_zero : twoRowAlpha 5 1 0 = 4 := by
  rw [twoRowAlpha_zero (by omega) (by omega)]
  norm_num [Int.toNat]

private lemma twoRowAlpha_five_two_zero : twoRowAlpha 5 2 0 = 5 := by
  have hc : Nat.choose 5 2 = 10 := by decide
  rw [twoRowAlpha_zero (by omega) (by omega)]
  norm_num [Int.toNat, hc]

private lemma twoRowAlpha_five_one_one : twoRowAlpha 5 1 1 = 3 := by
  have hk : 2 * 1 ≤ 5 := by omega
  have hnat := twoRowAlpha_nat hk (by omega : 2 * 1 ≤ 5)
  rw [Nat.cast_one] at hnat
  rw [hnat, alpha_def, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 :
      TauCeti.spechtChar (Nat.Partition.twoRow 5 1 hk) (Equiv.Perm.twoCyclePerm 5 0) = 4 := by
    rw [Equiv.Perm.twoCyclePerm_zero, spechtChar_twoRow_one 5 1 hk]
    norm_num
  have h1 :
      TauCeti.spechtChar (Nat.Partition.twoRow 5 1 hk) (Equiv.Perm.twoCyclePerm 5 1) = 2 := by
    have hs := twoRowChar_add_two_of_le (m := 3) (k := 1) (j := 1) (by omega) le_rfl (by omega)
    rw [twoRowChar_def, twoRowChar_zero, spechtChar_twoRow_one 3 1 (by omega)] at hs
    simpa [twoRowChar_def] using hs
  rw [h0, h1]
  norm_num

private lemma twoRowAlpha_five_two_one : twoRowAlpha 5 2 1 = 3 := by
  have hk : 2 * 2 ≤ 5 := by omega
  have hnat := twoRowAlpha_nat hk (by omega : 2 * 1 ≤ 5)
  rw [Nat.cast_ofNat] at hnat
  rw [hnat, alpha_def, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 :
      TauCeti.spechtChar (Nat.Partition.twoRow 5 2 hk) (Equiv.Perm.twoCyclePerm 5 0) = 5 := by
    have hc : Nat.choose 5 2 = 10 := by decide
    rw [Equiv.Perm.twoCyclePerm_zero, spechtChar_twoRow_one 5 2 hk]
    norm_num [hc]
  have h1 :
      TauCeti.spechtChar (Nat.Partition.twoRow 5 2 hk) (Equiv.Perm.twoCyclePerm 5 1) = 1 := by
    have hs := twoRowChar_add_two_of_eq_add_one (m := 3) (k := 2) (j := 1) rfl le_rfl (by omega)
    rw [twoRowChar_def, dite_eq_left (by omega : 2 ≤ 2), twoRowChar_zero,
      spechtChar_twoRow_one 3 0 (by omega)] at hs
    simpa [twoRowChar_def] using hs
  rw [h0, h1]
  norm_num

private lemma twoRowNormImm_starGraph_five_one_qOne :
    twoRowNormImm (by omega : 2 * 1 ≤ 5)
      ((SimpleGraph.starGraph (0 : Fin 5)).qLaplacian (1 : ℝ)) = 6 := by
  rw [eqn_main_ratio_fin (SimpleGraph.isTree_starGraph (0 : Fin 5))
    (by omega : 2 * 1 ≤ 5) (1 : ℝ)]
  rw [show 5 / 2 + 1 = 3 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  rw [starGraph_five_qLaplacianPoly_zero, starGraph_five_qLaplacianPoly_one,
    starGraph_five_qLaplacianPoly_two]
  simp [twoRowAlpha_five_one_zero, twoRowAlpha_five_one_one]
  norm_num

private lemma twoRowNormImm_starGraph_five_two_qOne :
    twoRowNormImm (by omega : 2 * 2 ≤ 5)
      ((SimpleGraph.starGraph (0 : Fin 5)).qLaplacian (1 : ℝ)) = 24 / 5 := by
  rw [eqn_main_ratio_fin (SimpleGraph.isTree_starGraph (0 : Fin 5))
    (by omega : 2 * 2 ≤ 5) (1 : ℝ)]
  rw [show 5 / 2 + 1 = 3 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  rw [starGraph_five_qLaplacianPoly_zero, starGraph_five_qLaplacianPoly_one,
    starGraph_five_qLaplacianPoly_two]
  simp [twoRowAlpha_five_two_zero, twoRowAlpha_five_two_one]
  norm_num

/-- Counterexample to `thm:two_row_imm_ineqs` (`draft.tex:276-285`): for the 5-vertex star tree
`T = SimpleGraph.starGraph (0 : Fin 5)`, `k = 2`, and `q = 1`, the paper's stated direction
$\overline{\mathrm{TwoRow\_imm}}_{k-1}(L_q(T)) \le \overline{\mathrm{TwoRow\_imm}}_k(L_q(T))$
fails because $6 > 24/5$. -/
theorem erratum_thm_two_row_imm_ineqs_counterexample :
    twoRowNormImm (by omega : 2 * 1 ≤ 5)
        ((SimpleGraph.starGraph (0 : Fin 5)).qLaplacian (1 : ℝ)) = 6 ∧
      twoRowNormImm (by omega : 2 * 2 ≤ 5)
        ((SimpleGraph.starGraph (0 : Fin 5)).qLaplacian (1 : ℝ)) = 24 / 5 ∧
      ¬ (twoRowNormImm (by omega : 2 * 1 ≤ 5)
          ((SimpleGraph.starGraph (0 : Fin 5)).qLaplacian (1 : ℝ)) ≤
        twoRowNormImm (by omega : 2 * 2 ≤ 5)
          ((SimpleGraph.starGraph (0 : Fin 5)).qLaplacian (1 : ℝ))) := by
  refine ⟨twoRowNormImm_starGraph_five_one_qOne, twoRowNormImm_starGraph_five_two_qOne, ?_⟩
  rw [twoRowNormImm_starGraph_five_one_qOne, twoRowNormImm_starGraph_five_two_qOne]
  norm_num

/-- Universal negation of the reversed inequality printed in `thm:two_row_imm_ineqs`
(`draft.tex:276-285`). -/
theorem erratum_thm_two_row_imm_ineqs_false :
    ¬ ∀ (n : ℕ), 5 ≤ n → ∀ (T : SimpleGraph (Fin n)) [DecidableRel T.Adj],
      T.IsTree → ∀ (k : ℕ), 2 ≤ k → ∀ (hkn : 2 * k ≤ n) (q : ℝ),
        twoRowNormImm (by omega : 2 * (k - 1) ≤ n) (T.qLaplacian q) ≤
          twoRowNormImm hkn (T.qLaplacian q) := by
  intro h
  have hle := h 5 le_rfl (SimpleGraph.starGraph (0 : Fin 5))
    (SimpleGraph.isTree_starGraph (0 : Fin 5)) 2 le_rfl (by omega) (1 : ℝ)
  exact erratum_thm_two_row_imm_ineqs_counterexample.2.2 hle

/-! ## 2. `rem:more_general_ineq` (`draft.tex:746-757`, `eqn:more_gen_ieq`) -/

private lemma trinomDiff_one_three_one : trinomDiff 1 3 1 = 2 := by
  rw [trinomDiff_def, show (1 : ℤ) - 1 = 0 by ring, trinomCoeff_one_right,
    trinomCoeff_zero_right]
  norm_num

private lemma trinomDiff_one_three_two : trinomDiff 1 3 2 = 3 := by
  have h2 := trinomCoeff_two_right 1 3
  rw [trinomDiff_def, show (2 : ℤ) - 1 = 1 by ring, trinomCoeff_one_right]
  norm_num at h2 ⊢
  linarith

private lemma trinomDiff_two_three_one : trinomDiff 2 3 1 = 5 := by
  rw [trinomDiff_two_eq_choose (by omega)]
  norm_num [Int.toNat]

private lemma trinomDiff_two_three_two : trinomDiff 2 3 2 = 9 := by
  have hc : Nat.choose 6 2 = 15 := by decide
  rw [trinomDiff_two_eq_choose (by omega)]
  norm_num [Int.toNat, hc]

private lemma trinomDiff_one_two_one : trinomDiff 1 2 1 = 1 := by
  rw [trinomDiff_def, show (1 : ℤ) - 1 = 0 by ring, trinomCoeff_one_right,
    trinomCoeff_zero_right]
  norm_num

private lemma trinomDiff_one_two_two : trinomDiff 1 2 2 = 1 := by
  have h2 := trinomCoeff_two_right 1 2
  rw [trinomDiff_def, show (2 : ℤ) - 1 = 1 by ring, trinomCoeff_one_right]
  norm_num at h2 ⊢
  linarith

private lemma trinomDiff_two_two_one : trinomDiff 2 2 1 = 3 := by
  rw [trinomDiff_two_eq_choose (by omega)]
  norm_num [Int.toNat]

private lemma trinomDiff_two_two_two : trinomDiff 2 2 2 = 2 := by
  have hc : Nat.choose 4 2 = 6 := by decide
  rw [trinomDiff_two_eq_choose (by omega)]
  norm_num [Int.toNat, hc]

/-- Counterexample to the reversed `≥` inequality in `rem:more_general_ineq`
(`draft.tex:746-757`, `eqn:more_gen_ieq`) at `r = 1`, `s = 1`, `ℓ = 3`, `k = 1`:
`1 / 3 < 2 / 5`. -/
theorem erratum_rem_more_general_ineq_counterexample :
    (trinomDiff 1 3 (1 + 1) : ℚ) / (trinomDiff 2 3 (1 + 1) : ℚ) = 1 / 3 ∧
      (trinomDiff 1 3 1 : ℚ) / (trinomDiff 2 3 1 : ℚ) = 2 / 5 ∧
      ¬ ((trinomDiff 1 3 1 : ℚ) / (trinomDiff 2 3 1 : ℚ) ≤
        (trinomDiff 1 3 (1 + 1) : ℚ) / (trinomDiff 2 3 (1 + 1) : ℚ)) := by
  rw [show (1 : ℤ) + 1 = 2 by ring, trinomDiff_one_three_two, trinomDiff_two_three_two,
    trinomDiff_one_three_one, trinomDiff_two_three_one]
  norm_num

/-- Counterexample showing that even after reversing `≥` to `≤`, the unbounded statement in
`rem:more_general_ineq` (`draft.tex:746-757`) still fails for `r = 1`, `s = 1`, `ℓ = 2`,
`k = 1`: `1 / 2 > 1 / 3`. -/
theorem erratum_rem_more_general_ineq_ell_two_counterexample :
    (trinomDiff 1 2 2 : ℚ) / (trinomDiff 2 2 2 : ℚ) = 1 / 2 ∧
      (trinomDiff 1 2 1 : ℚ) / (trinomDiff 2 2 1 : ℚ) = 1 / 3 ∧
      ¬ ((trinomDiff 1 2 2 : ℚ) / (trinomDiff 2 2 2 : ℚ) ≤
        (trinomDiff 1 2 1 : ℚ) / (trinomDiff 2 2 1 : ℚ)) := by
  rw [trinomDiff_one_two_two, trinomDiff_two_two_two, trinomDiff_one_two_one,
    trinomDiff_two_two_one]
  norm_num

/-! ## 3. `lem:ank:rec:1` Part (1) (`TwoRow.tex:16-24`): Diagonal Failure -/

private def tabLastRef : List (List ℤ) :=
  [ [1], [1, 0], [1, 1, 1], [1, 2, 3, 1], [1, 3, 6, 6, 3], [1, 4, 10, 15, 15, 6],
    [1, 5, 15, 29, 40, 36, 15], [1, 6, 21, 49, 84, 105, 91, 36],
    [1, 7, 28, 76, 154, 238, 280, 232, 91],
    [1, 8, 36, 111, 258, 468, 672, 750, 603, 232] ]

private lemma lastTable_of_tab {ℓ k : ℕ} (hℓ : ℓ < 10) (hk : k < ℓ + 1) :
    some (lastTable ℓ (k : ℤ)) = (tabLastRef[ℓ]?).bind (·[k]?) := by
  have h := congrArg (fun L : List (List ℤ) ↦ (L[ℓ]?).bind (·[k]?)) example_tab_last
  rw [List.getElem?_map, List.getElem?_range hℓ, Option.map_some] at h
  change ((List.map (fun k : ℤ ↦ lastTable ℓ k)
      ((List.range (ℓ + 1)).flatMap fun a : ℕ ↦ [(a : ℤ)]))[k]?) =
    (tabLastRef[ℓ]?).bind (·[k]?) at h
  have hflat : ((List.range (ℓ + 1)).flatMap fun a : ℕ ↦ [(a : ℤ)]) =
      (List.range (ℓ + 1)).map Nat.cast := by
    induction List.range (ℓ + 1) <;> simp [*]
  rw [hflat, List.getElem?_map, List.getElem?_map, List.getElem?_range hk,
    Option.map_some, Option.map_some] at h
  exact h

private lemma lastTable_val {ℓ k : ℕ} {k' v : ℤ} (hℓ : ℓ < 10) (hk : k < ℓ + 1)
    (hk' : (k : ℤ) = k') (hv : (tabLastRef[ℓ]?).bind (·[k]?) = some v) :
    lastTable ℓ k' = v := by
  rw [← hk']
  exact Option.some.inj ((lastTable_of_tab hℓ hk).trans hv)

private lemma lastTable_2_0 : lastTable 2 0 = 1 :=
  lastTable_val (ℓ := 2) (k := 0) (by omega) (by omega) (by norm_num) rfl

private lemma lastTable_2_1 : lastTable 2 1 = 1 :=
  lastTable_val (ℓ := 2) (k := 1) (by omega) (by omega) (by norm_num) rfl

private lemma lastTable_2_2 : lastTable 2 2 = 1 :=
  lastTable_val (ℓ := 2) (k := 2) (by omega) (by omega) (by norm_num) rfl

private lemma lastTable_3_1 : lastTable 3 1 = 2 :=
  lastTable_val (ℓ := 3) (k := 1) (by omega) (by omega) (by norm_num) rfl

private lemma lastTable_3_2 : lastTable 3 2 = 3 :=
  lastTable_val (ℓ := 3) (k := 2) (by omega) (by omega) (by norm_num) rfl

private lemma lastTable_3_3 : lastTable 3 3 = 1 :=
  lastTable_val (ℓ := 3) (k := 3) (by omega) (by omega) (by norm_num) rfl

private lemma lastTable_4_3 : lastTable 4 3 = 6 :=
  lastTable_val (ℓ := 4) (k := 3) (by omega) (by omega) (by norm_num) rfl

private lemma lastTable_4_4 : lastTable 4 4 = 3 :=
  lastTable_val (ℓ := 4) (k := 4) (by omega) (by omega) (by norm_num) rfl

private lemma lastTable_5_4 : lastTable 5 4 = 15 :=
  lastTable_val (ℓ := 5) (k := 4) (by omega) (by omega) (by norm_num) rfl

private lemma lastTable_5_5 : lastTable 5 5 = 6 :=
  lastTable_val (ℓ := 5) (k := 5) (by omega) (by omega) (by norm_num) rfl

private lemma lastTable_6_5 : lastTable 6 5 = 36 :=
  lastTable_val (ℓ := 6) (k := 5) (by omega) (by omega) (by norm_num) rfl

private lemma lastTable_6_6 : lastTable 6 6 = 15 :=
  lastTable_val (ℓ := 6) (k := 6) (by omega) (by omega) (by norm_num) rfl

/-- Concrete diagonal counterexample to `lem:ank:rec:1` part (1) (`TwoRow.tex:16-24`) at
`ℓ = k = 3`: `lastTable 3 3 = 1 ≠ 2 = lastTable 2 3 + lastTable 2 2 + lastTable 2 1`. -/
theorem erratum_lem_ank_rec_1_diagonal_counterexample :
    lastTable 3 3 = 1 ∧
      lastTable 2 3 + lastTable 2 2 + lastTable 2 1 = 2 ∧
      lastTable 3 3 ≠ lastTable 2 3 + lastTable 2 2 + lastTable 2 1 := by
  have h23 : lastTable 2 3 = 0 := lastTable_of_not_mem (by omega)
  refine ⟨lastTable_3_3, by rw [h23, lastTable_2_2, lastTable_2_1]; norm_num, ?_⟩
  rw [lastTable_3_3, h23, lastTable_2_2, lastTable_2_1]
  norm_num

/-- General diagonal disproof of `lem:ank:rec:1` part (1) (`TwoRow.tex:16-24`): for every
`ℓ ≥ 3`, the zero-padded `lastTable` satisfies
`lastTable ℓ ℓ ≠ lastTable (ℓ - 1) ℓ + lastTable (ℓ - 1) (ℓ - 1) + lastTable (ℓ - 1) (ℓ - 2)`
because `lastTable ℓ ℓ = lastTable (ℓ - 1) (ℓ - 2)` while `0 < lastTable (ℓ - 1) (ℓ - 1)`. -/
theorem erratum_lem_ank_rec_1_diagonal_forall {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    lastTable ℓ (ℓ : ℤ) ≠
      lastTable (ℓ - 1) (ℓ : ℤ) + lastTable (ℓ - 1) ((ℓ : ℤ) - 1) +
        lastTable (ℓ - 1) ((ℓ : ℤ) - 2) := by
  have hself := lastTable_self (by omega : 2 ≤ ℓ)
  have h0 : lastTable (ℓ - 1) (ℓ : ℤ) = 0 := lastTable_of_not_mem (by omega)
  have hpos : 0 < lastTable (ℓ - 1) ((ℓ : ℤ) - 1) :=
    lastTable_pos (by omega : 2 ≤ ℓ - 1) (by omega) (by omega)
  omega

/-! ## 4. `lem:ank:rec:2` (`TwoRow.tex:93-98`): Counterexamples at `(3,1), (4,3), (6,5)` -/

/-- Explicit counterexamples to `lem:ank:rec:2` (`TwoRow.tex:93-98`) at
`(ℓ, k) ∈ {(3, 1), (4, 3), (6, 5)}`. -/
theorem erratum_lem_ank_rec_2_counterexamples :
    ((lastTable 3 2 : ℚ) / (lastTable 2 1 : ℚ) = 3 ∧
      (lastTable 3 1 : ℚ) / (lastTable 2 0 : ℚ) = 2 ∧
      ¬ ((lastTable 3 2 : ℚ) / (lastTable 2 1 : ℚ) ≤
        (lastTable 3 1 : ℚ) / (lastTable 2 0 : ℚ))) ∧
    ((lastTable 4 4 : ℚ) / (lastTable 3 3 : ℚ) = 3 ∧
      (lastTable 4 3 : ℚ) / (lastTable 3 2 : ℚ) = 2 ∧
      ¬ ((lastTable 4 4 : ℚ) / (lastTable 3 3 : ℚ) ≤
        (lastTable 4 3 : ℚ) / (lastTable 3 2 : ℚ))) ∧
    ((lastTable 6 6 : ℚ) / (lastTable 5 5 : ℚ) = 5 / 2 ∧
      (lastTable 6 5 : ℚ) / (lastTable 5 4 : ℚ) = 12 / 5 ∧
      ¬ ((lastTable 6 6 : ℚ) / (lastTable 5 5 : ℚ) ≤
        (lastTable 6 5 : ℚ) / (lastTable 5 4 : ℚ))) := by
  rw [lastTable_2_0, lastTable_2_1, lastTable_3_1, lastTable_3_2, lastTable_3_3,
    lastTable_4_3, lastTable_4_4, lastTable_5_4, lastTable_5_5, lastTable_6_5, lastTable_6_6]
  norm_num

/-! ## 5. `cor:ank:rec` (`TwoRow.tex:127-136`): Counterexamples at `(3,1), (4,3), (6,5)` -/

/-- Explicit counterexamples to Part (1) of `cor:ank:rec` (`TwoRow.tex:127-136`) at
`(ℓ, k) ∈ {(3, 1), (4, 3), (6, 5)}`. -/
theorem erratum_cor_ank_rec_counterexamples :
    ((lastTable 3 2 : ℚ) / (lastTable 3 1 : ℚ) = 3 / 2 ∧
      (lastTable 2 1 : ℚ) / (lastTable 2 0 : ℚ) = 1 ∧
      ¬ ((lastTable 3 2 : ℚ) / (lastTable 3 1 : ℚ) ≤
        (lastTable 2 1 : ℚ) / (lastTable 2 0 : ℚ))) ∧
    ((lastTable 4 4 : ℚ) / (lastTable 4 3 : ℚ) = 1 / 2 ∧
      (lastTable 3 3 : ℚ) / (lastTable 3 2 : ℚ) = 1 / 3 ∧
      ¬ ((lastTable 4 4 : ℚ) / (lastTable 4 3 : ℚ) ≤
        (lastTable 3 3 : ℚ) / (lastTable 3 2 : ℚ))) ∧
    ((lastTable 6 6 : ℚ) / (lastTable 6 5 : ℚ) = 5 / 12 ∧
      (lastTable 5 5 : ℚ) / (lastTable 5 4 : ℚ) = 2 / 5 ∧
      ¬ ((lastTable 6 6 : ℚ) / (lastTable 6 5 : ℚ) ≤
        (lastTable 5 5 : ℚ) / (lastTable 5 4 : ℚ))) := by
  rw [lastTable_2_0, lastTable_2_1, lastTable_3_1, lastTable_3_2, lastTable_3_3,
    lastTable_4_3, lastTable_4_4, lastTable_5_4, lastTable_5_5, lastTable_6_5, lastTable_6_6]
  norm_num

/-- Counterexamples to Part (2) of `cor:ank:rec` (`TwoRow.tex:132-135`) at `r = 1` for
`(ℓ, k) ∈ {(3, 1), (4, 3), (6, 5)}`. -/
theorem erratum_cor_ank_rec_part2_counterexamples :
    ¬ ((lastTable (3 : ℕ) (1 + 1) : ℚ) / (lastTable 3 1 : ℚ) ≤
        (lastTable (3 - 1) ((1 : ℤ) + 1 - 1) : ℚ) /
          (lastTable (3 - 1) ((1 : ℤ) - 1) : ℚ)) ∧
    ¬ ((lastTable (4 : ℕ) (3 + 1) : ℚ) / (lastTable 4 3 : ℚ) ≤
        (lastTable (4 - 1) ((3 : ℤ) + 1 - 1) : ℚ) /
          (lastTable (4 - 1) ((3 : ℤ) - 1) : ℚ)) ∧
    ¬ ((lastTable (6 : ℕ) (5 + 1) : ℚ) / (lastTable 6 5 : ℚ) ≤
        (lastTable (6 - 1) ((5 : ℤ) + 1 - 1) : ℚ) /
          (lastTable (6 - 1) ((5 : ℤ) - 1) : ℚ)) := by
  have h1 := erratum_cor_ank_rec_counterexamples.1.2.2
  have h2 := erratum_cor_ank_rec_counterexamples.2.1.2.2
  have h3 := erratum_cor_ank_rec_counterexamples.2.2.2.2
  norm_num at h1 h2 h3 ⊢
  exact ⟨h1, h2, h3⟩

/-! ## 6. `lem:murn-naka-based-recur` (`draft.tex:484, 488-492`): Missing `2 * k ≤ n` -/

/-- Counterexamples to `lem:murn-naka-based-recur` (`draft.tex:488-492`) when `2 * k > n`:
at `(n, k, i) = (5, 3, 0)` we have `0 ≠ 2`, and at `(n, k, i) = (3, 2, 0)` we have `0 ≠ 1`. -/
theorem erratum_lem_murn_naka_based_recur_counterexample :
    (twoRowAlpha 5 3 0 = 0 ∧
      twoRowAlpha 4 3 0 + twoRowAlpha 4 2 0 = 2 ∧
      twoRowAlpha 5 3 0 ≠ twoRowAlpha 4 3 0 + twoRowAlpha 4 2 0) ∧
    (twoRowAlpha 3 2 0 = 0 ∧
      twoRowAlpha 2 2 0 + twoRowAlpha 2 1 0 = 1 ∧
      twoRowAlpha 3 2 0 ≠ twoRowAlpha 2 2 0 + twoRowAlpha 2 1 0) := by
  have h53 : twoRowAlpha 5 3 0 = 0 := twoRowAlpha_eq_zero_of_lt_k (by omega) 0
  have h43 : twoRowAlpha 4 3 0 = 0 := twoRowAlpha_eq_zero_of_lt_k (by omega) 0
  have h42 : twoRowAlpha 4 2 0 = 2 := by
    have hc : Nat.choose 4 2 = 6 := by decide
    rw [twoRowAlpha_zero (by omega) (by omega)]
    norm_num [Int.toNat, hc]
  have h32 : twoRowAlpha 3 2 0 = 0 := twoRowAlpha_eq_zero_of_lt_k (by omega) 0
  have h22 : twoRowAlpha 2 2 0 = 0 := twoRowAlpha_eq_zero_of_lt_k (by omega) 0
  have h21 : twoRowAlpha 2 1 0 = 1 := by
    rw [twoRowAlpha_zero (by omega) (by omega)]
    norm_num [Int.toNat]
  refine ⟨⟨h53, by rw [h43, h42]; norm_num, by rw [h53, h43, h42]; norm_num⟩,
    ⟨h32, by rw [h22, h21]; norm_num, by rw [h32, h22, h21]; norm_num⟩⟩

end Papers.arxiv_2307_15985

end
