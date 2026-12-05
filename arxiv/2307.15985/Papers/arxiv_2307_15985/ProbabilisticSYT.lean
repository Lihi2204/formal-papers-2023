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

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Papers.arxiv_2307_15985.PathBijections
public import Papers.arxiv_2307_15985.TwoRowRecurrence

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis

/-!
# Combinatorial, Catalan--Riordan, and Probabilistic SYT Interpretations

This module connects the algebraic generating-polynomial identities and ratio inequalities for
`twoRowAlpha` in `TwoRowRecurrence` with the lattice-path and Standard Young Tableau bijections
in `LatticePaths` and `PathBijections`:

1. **Last-row Generalized Riordan and no-odd-peak path enumeration** (`lem:riordan-dyck`):
   `twoRowAlpha_last_eq_card_GRP`, `twoRowAlpha_two_mul_self_eq_riordan`, `lem_riordan_dyck`,
   and `lem_riordan_dyck_not_hasOddPeak`.
2. **Restricted odd-peak path enumeration** (`lem:convol_binom_type`, `lem:convol_binom_type_odd`,
   `rem:interpret_path_length`): `lem_convol_binom_type`, `twoRowAlpha_two_mul_zero_eq_catalan`,
   `catalan_eq_sum_choose_riordan`, `example_binomial_riordan_eight`, and
   `lem_convol_binom_type_odd`.
3. **Probabilistic ratio monotonicity** (`lem:prob_interpret_paths` and `lem:prob_interpret_syt`):
   `card_NLP_oddPeakInSet_eq_twoRowAlpha`, `card_NLP_eq_twoRowAlpha_zero`,
   `lem_prob_interpret_paths`, and `lem_prob_interpret_syt`.

All results use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2307_15985

open scoped BigOperators

/-! ## 1. Last-Row Generalized Riordan and No-Odd-Peak Interpretations (`lem:riordan-dyck`) -/

private lemma coeff_trinomNat_cast_int (ℓ j : ℕ) :
    (((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ ℓ).coeff j : ℤ) =
      trinomCoeff 1 ℓ j := by
  rw [trinomCoeff_of_nonneg (Int.natCast_nonneg j), Int.toNat_natCast]
  have hmap :
      (((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ ℓ).map
        (Nat.castRingHom ℤ)) =
      (1 + ((1 : ℕ) : ℤ) • Polynomial.X + Polynomial.X ^ 2) ^ ℓ := by
    simp [Polynomial.map_add, Polynomial.map_pow, one_smul]
  rw [← hmap, Polynomial.coeff_map]
  rfl

/-- Last-row identification with Generalized Riordan paths: for `k ≤ ℓ`,
$\alpha_{2\ell, k, \ell} = |\mathrm{GRP}(\ell, \ell - k)|$. -/
theorem twoRowAlpha_last_eq_card_GRP (ℓ k : ℕ) (hk : k ≤ ℓ) :
    twoRowAlpha (2 * ℓ) k ℓ = (Fintype.card (GRP ℓ (ℓ - k)) : ℚ) := by
  have hnn : 0 ≤ twoRowAlpha (2 * ℓ) (k : ℤ) ℓ := twoRowAlpha_nonneg (2 * ℓ) k ℓ
  rw [twoRowAlpha_last_eq_lastTable, lastTable_of_mem (Int.natCast_nonneg k) (by omega),
    lastEntry_def, trinomDiff_def] at hnn ⊢
  rw [card_GRP_sub ℓ (ℓ - k) (Nat.sub_le ℓ k)]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Nat.sub_zero, ↓reduceIte, Nat.sub_self, Nat.cast_zero, zero_sub,
      trinomCoeff_of_neg (by omega : (-1 : ℤ) < 0), sub_zero]
    have hc := congrArg (Int.cast : ℤ → ℚ) (coeff_trinomNat_cast_int ℓ 0)
    push_cast at hc
    exact hc.symm
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hne : ℓ - k ≠ ℓ := by omega
    rw [ite_eq_right hne, show ℓ - (ℓ - k) = k by omega,
      show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega]
    have hc1 := coeff_trinomNat_cast_int ℓ k
    have hc2 := coeff_trinomNat_cast_int ℓ (k - 1)
    have hle_int : (0 : ℤ) ≤ trinomCoeff 1 ℓ k - trinomCoeff 1 ℓ (k - 1 : ℕ) := by
      exact_mod_cast hnn
    have hle_nat :
        ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ ℓ).coeff (k - 1) ≤
          ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ ℓ).coeff k := by
      omega
    rw [Nat.cast_sub hle_nat, ← hc1, ← hc2]
    push_cast
    rfl

/-- Central last-row Riordan evaluation: $\alpha_{2\ell, \ell, \ell} = R_\ell$. -/
theorem twoRowAlpha_two_mul_self_eq_riordan (ℓ : ℕ) :
    twoRowAlpha (2 * ℓ) ℓ ℓ = (Nat.riordan ℓ : ℚ) := by
  rw [twoRowAlpha_last_eq_card_GRP ℓ ℓ le_rfl, Nat.sub_self, card_GRP_zero]

/-- **Odd-peak-free generalized Dyck path interpretation** (`lem:riordan-dyck`):
for `k ≤ ℓ`, $\alpha_{2\ell, k, \ell}$ counts generalized Dyck paths in `NLP (2 * ℓ) k` whose
2-step odd-peak block set is empty (`oddPeakBlocks Q = ∅`). -/
theorem lem_riordan_dyck (ℓ k : ℕ) (hk : k ≤ ℓ) :
    twoRowAlpha (2 * ℓ) k ℓ =
      (Fintype.card { Q : NLP (2 * ℓ) k // oddPeakBlocks Q = ∅ } : ℚ) := by
  rw [twoRowAlpha_last_eq_card_GRP ℓ k hk, ← card_NLP_noOddPeak ℓ k hk]

/-- Equivalent form of `lem_riordan_dyck` phrased directly in terms of `¬ HasOddPeak Q`. -/
theorem lem_riordan_dyck_not_hasOddPeak (ℓ k : ℕ) (hk : k ≤ ℓ) :
    twoRowAlpha (2 * ℓ) k ℓ = (Fintype.card { Q : NLP (2 * ℓ) k // ¬ HasOddPeak Q } : ℚ) := by
  rw [lem_riordan_dyck ℓ k hk]
  congr 1
  exact Fintype.card_congr
    (Equiv.subtypeEquivRight fun Q ↦ oddPeakBlocks_eq_empty_iff_not_hasOddPeak Q)

/-! ## 2. Restricted Odd-Peak Interpretations and Catalan--Riordan Identity -/

/-- **Even-length odd-peak restriction interpretation** (`lem:convol_binom_type`):
for `k ≤ ℓ` and `i ≤ ℓ`, $\alpha_{2\ell, k, i}$ counts paths `P : NLP (2 * ℓ) k` whose odd-height
peaks belong to the 1-based prefix $D_{\ell - i} = \{1, \dots, \ell - i\}$ (equivalently, 0-based
2-step block indices `j : Fin (2 * ℓ / 2)` satisfy `j.1 < ℓ - i`). -/
theorem lem_convol_binom_type (ℓ k i : ℕ) (hk : k ≤ ℓ) (hi : i ≤ ℓ) :
    twoRowAlpha (2 * ℓ) k i =
      (Fintype.card { P : NLP (2 * ℓ) k // ∀ j ∈ oddPeakBlocks P, j.1 < ℓ - i } : ℚ) := by
  have hsub :
      ∑ t ∈ Finset.range (ℓ - i + 1),
        ((ℓ - i).choose t : ℚ) * twoRowAlpha (2 * (ℓ - t)) ((k : ℤ) - t) (ℓ - t) =
      ∑ t ∈ Finset.range (min k (ℓ - i) + 1),
        ((ℓ - i).choose t : ℚ) * twoRowAlpha (2 * (ℓ - t)) ((k : ℤ) - t) (ℓ - t) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega : min k (ℓ - i) + 1 ≤ ℓ - i + 1))
      fun t ht hnot ↦ ?_
    rw [Finset.mem_range] at ht hnot
    rw [twoRowAlpha_eq_zero_of_neg (by omega : (k : ℤ) - t < 0), mul_zero]
  rw [lem_binomial_riordan ℓ k i hk hi, hsub,
    card_NLP_oddPeakInSet ℓ k (ℓ - i) hk (Nat.sub_le ℓ i)]
  push_cast
  rw [Fin.sum_univ_eq_sum_range (fun t ↦
    ((ℓ - i).choose t : ℚ) * (Fintype.card (GRP (ℓ - t) (ℓ - k)) : ℚ))]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [Finset.mem_range] at ht
  have htk : t ≤ k := by omega
  have hti : t ≤ ℓ - i := by omega
  rw [show (k : ℤ) - t = ((k - t : ℕ) : ℤ) by omega,
    twoRowAlpha_last_eq_card_GRP (ℓ - t) (k - t) (by omega),
    show (ℓ - t) - (k - t) = ℓ - k by omega]

/-- Catalan specialization of `twoRowAlpha` (`rem:interpret_path_length`):
$\alpha_{2\ell, \ell, 0} = C_\ell$. -/
theorem twoRowAlpha_two_mul_zero_eq_catalan (ℓ : ℕ) :
    twoRowAlpha (2 * ℓ) ℓ 0 = (catalan ℓ : ℚ) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · rw [Nat.mul_zero, Nat.cast_zero, twoRowAlpha_zero_eq_one (Nat.zero_le _),
      catalan_zero, Nat.cast_one]
  · rw [twoRowAlpha_zero (Int.natCast_nonneg ℓ) (by simp),
      ite_eq_right (by omega : (ℓ : ℤ) ≠ 0), Int.toNat_natCast]
    have hcb : (2 * ℓ).choose ℓ = (ℓ + 1) * catalan ℓ := by
      rw [← Nat.centralBinom_eq_two_mul_choose, succ_mul_catalan_eq_centralBinom]
    have hpred : (2 * ℓ).choose (ℓ - 1) = ℓ * catalan ℓ := by
      have hrec := Nat.choose_succ_right_eq (2 * ℓ) (ℓ - 1)
      rw [Nat.sub_add_cancel hℓ] at hrec
      have hmul : (2 * ℓ).choose (ℓ - 1) * (ℓ + 1) = (ℓ * catalan ℓ) * (ℓ + 1) := by
        calc
          (2 * ℓ).choose (ℓ - 1) * (ℓ + 1)
              = (2 * ℓ).choose (ℓ - 1) * (2 * ℓ - (ℓ - 1)) := by congr 1; omega
          _ = (2 * ℓ).choose ℓ * ℓ := hrec.symm
          _ = (ℓ * catalan ℓ) * (ℓ + 1) := by rw [hcb]; ring
      exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos ℓ) hmul
    rw [hcb, hpred]
    push_cast
    ring

/-- **Catalan--Riordan binomial convolution** (`rem:interpret_path_length`):
$C_\ell = \sum_{t = 0}^{\ell} \binom{\ell}{t} R_{\ell - t}$. -/
theorem catalan_eq_sum_choose_riordan (ℓ : ℕ) :
    catalan ℓ = ∑ t ∈ Finset.range (ℓ + 1), ℓ.choose t * Nat.riordan (ℓ - t) := by
  suffices h : (catalan ℓ : ℚ) =
      ((∑ t ∈ Finset.range (ℓ + 1), ℓ.choose t * Nat.riordan (ℓ - t) : ℕ) : ℚ) from
    Nat.cast_injective h
  rw [← twoRowAlpha_two_mul_zero_eq_catalan ℓ, lem_binomial_riordan ℓ ℓ 0 le_rfl (Nat.zero_le ℓ),
    Nat.sub_zero]
  push_cast
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htl : t ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  rw [show (ℓ : ℤ) - t = ((ℓ - t : ℕ) : ℤ) by omega, twoRowAlpha_two_mul_self_eq_riordan]

/-- Numerical illustration of the binomial--Riordan expansion for `n = 8` (`draft.tex:1375-1401`):
diagonal Riordan values `1, 0, 1, 1, 3` for `ℓ = 0..4` and the last-column sums
`twoRowAlpha 8 4 3..0` equal to `4, 6, 9, 14`. -/
theorem example_binomial_riordan_eight :
    (twoRowAlpha 0 0 0 = 1 ∧ twoRowAlpha 2 1 1 = 0 ∧ twoRowAlpha 4 2 2 = 1 ∧
        twoRowAlpha 6 3 3 = 1 ∧ twoRowAlpha 8 4 4 = 3) ∧
      (twoRowAlpha 8 4 3 = 4 ∧
        twoRowAlpha 8 4 3 = twoRowAlpha 8 4 4 + twoRowAlpha 6 3 3) ∧
      (twoRowAlpha 8 4 2 = 6 ∧
        twoRowAlpha 8 4 2 = twoRowAlpha 8 4 4 + 2 * twoRowAlpha 6 3 3 + twoRowAlpha 4 2 2) ∧
      (twoRowAlpha 8 4 1 = 9 ∧
        twoRowAlpha 8 4 1 =
          twoRowAlpha 8 4 4 + 3 * twoRowAlpha 6 3 3 + 3 * twoRowAlpha 4 2 2 +
            twoRowAlpha 2 1 1) ∧
      (twoRowAlpha 8 4 0 = 14 ∧
        twoRowAlpha 8 4 0 =
          twoRowAlpha 8 4 4 + 4 * twoRowAlpha 6 3 3 + 6 * twoRowAlpha 4 2 2 +
            4 * twoRowAlpha 2 1 1 + twoRowAlpha 0 0 0) := by
  have h0 : twoRowAlpha 0 0 0 = 1 := by
    simpa using
      (twoRowAlpha_two_mul_self_eq_riordan 0).trans (by rw [Nat.riordan_zero, Nat.cast_one])
  have h1 : twoRowAlpha 2 1 1 = 0 := by
    simpa using
      (twoRowAlpha_two_mul_self_eq_riordan 1).trans (by rw [Nat.riordan_one, Nat.cast_zero])
  have h2 : twoRowAlpha 4 2 2 = 1 := by
    simpa using
      (twoRowAlpha_two_mul_self_eq_riordan 2).trans (by rw [Nat.riordan_two, Nat.cast_one])
  have h3 : twoRowAlpha 6 3 3 = 1 := by
    simpa using
      (twoRowAlpha_two_mul_self_eq_riordan 3).trans (by rw [Nat.riordan_three, Nat.cast_one])
  have h4 : twoRowAlpha 8 4 4 = 3 := by
    simpa using
      (twoRowAlpha_two_mul_self_eq_riordan 4).trans (by rw [Nat.riordan_four]; norm_num)
  have hs3 : twoRowAlpha 8 4 3 = twoRowAlpha 8 4 4 + twoRowAlpha 6 3 3 := by
    have hbr := lem_binomial_riordan 4 4 3 le_rfl (by omega)
    simp only [Nat.reduceSub, Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, Nat.choose_zero_right, Nat.choose_one_right,
      Nat.cast_one, one_mul, Nat.sub_zero, Nat.cast_ofNat] at hbr
    norm_num at hbr ⊢; exact hbr
  have hs2 : twoRowAlpha 8 4 2 =
      twoRowAlpha 8 4 4 + 2 * twoRowAlpha 6 3 3 + twoRowAlpha 4 2 2 := by
    have hbr := lem_binomial_riordan 4 4 2 le_rfl (by omega)
    simp only [Nat.reduceSub, Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
      Nat.cast_one, one_mul, Nat.sub_zero, Nat.cast_ofNat] at hbr
    norm_num at hbr ⊢; linarith
  have hs1 : twoRowAlpha 8 4 1 =
      twoRowAlpha 8 4 4 + 3 * twoRowAlpha 6 3 3 + 3 * twoRowAlpha 4 2 2 +
        twoRowAlpha 2 1 1 := by
    have hbr := lem_binomial_riordan 4 4 1 le_rfl (by omega)
    have hc32 : Nat.choose 3 2 = 3 := by decide
    simp only [Nat.reduceSub, Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
      hc32, Nat.cast_one, one_mul, Nat.sub_zero, Nat.cast_ofNat] at hbr
    norm_num at hbr ⊢; linarith
  have hs0 : twoRowAlpha 8 4 0 =
      twoRowAlpha 8 4 4 + 4 * twoRowAlpha 6 3 3 + 6 * twoRowAlpha 4 2 2 +
        4 * twoRowAlpha 2 1 1 + twoRowAlpha 0 0 0 := by
    have hbr := lem_binomial_riordan 4 4 0 le_rfl (Nat.zero_le 4)
    have hc42 : Nat.choose 4 2 = 6 := by decide
    have hc43 : Nat.choose 4 3 = 4 := by decide
    simp only [Nat.reduceSub, Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
      hc42, hc43, Nat.cast_one, one_mul, Nat.sub_zero, Nat.cast_ofNat] at hbr
    norm_num at hbr ⊢; linarith
  refine ⟨⟨h0, h1, h2, h3, h4⟩, ⟨?_, hs3⟩, ⟨?_, hs2⟩, ⟨?_, hs1⟩, ⟨?_, hs0⟩⟩ <;> linarith

/-- Worked diagram witness (`fig:catalan-4-base` and `fig:catalan-4-all`, `draft.tex:1460-1483`):
`NLP 8 4` has cardinality `14 = C_4`, partitioned by the number `t ∈ {0, 1, 2, 3, 4}` of
odd-height `UD` peaks into `[3, 4, 6, 0, 1]` paths (`3` base paths of semi-length `4`, `4` from
`m = 3`, `6` from `m = 2`, `0` from `m = 1`, and `1` from `m = 0`). -/
theorem example_catalan_four_paths :
    Fintype.card (NLP 8 4) = 14 ∧
      ((List.range 5).map fun t : ℕ ↦ Nat.choose 4 t * Fintype.card (GRP (4 - t) 0)) =
        [3, 4, 6, 0, 1] := by
  have hcard : Fintype.card (NLP 8 4) = 14 := by
    rw [card_NLP 8 4 (by omega)]
    decide
  refine ⟨hcard, ?_⟩
  simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
    List.nil_append, List.singleton_append, card_GRP_zero, Nat.sub_zero,
    show 4 - 1 = 3 by omega, show 4 - 2 = 2 by omega, show 4 - 3 = 1 by omega, Nat.sub_self,
    Nat.riordan_zero, Nat.riordan_one, Nat.riordan_two, Nat.riordan_three, Nat.riordan_four]
  decide

/-- **Odd-length odd-peak restriction interpretation** (`lem:convol_binom_type_odd`):
for `k ≤ ℓ` and `i ≤ ℓ`, $\alpha_{2\ell + 1, k, i}$ counts paths `P : NLP (2 * ℓ + 1) k` whose
odd-height peaks belong to $D_{\ell - i} = \{1, \dots, \ell - i\}$ (0-based block index
`j.1 < ℓ - i`). -/
theorem lem_convol_binom_type_odd (ℓ k i : ℕ) (hk : k ≤ ℓ) (hi : i ≤ ℓ) :
    twoRowAlpha (2 * ℓ + 1) k i =
      (Fintype.card { P : NLP (2 * ℓ + 1) k // ∀ j ∈ oddPeakBlocks P, j.1 < ℓ - i } : ℚ) := by
  rw [twoRowAlpha_add_one (m := 2 * ℓ) (k := (k : ℤ)) (i := i) (by omega) (by omega),
    card_NLP_odd_oddPeakInSet ℓ k (ℓ - i) hk,
    lem_convol_binom_type ℓ k i hk hi]
  push_cast
  congr 1
  by_cases hk1 : 1 ≤ k
  · rw [ite_eq_left hk1, show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega,
      lem_convol_binom_type ℓ (k - 1) i (by omega) hi]
  · rw [ite_eq_right hk1, twoRowAlpha_eq_zero_of_neg (by omega : (k : ℤ) - 1 < 0)]

/-! ## 3. Probabilistic Interpretations (`lem:prob_interpret_paths` / `lem:prob_interpret_syt`) -/

/-- Unified parity-independent odd-peak path count formula: for `2 * k ≤ n` and `2 * i ≤ n`,
the number of paths `P : NLP n k` with all odd-height peaks in `j.1 < n / 2 - i` equals
`twoRowAlpha n k i`. -/
theorem card_NLP_oddPeakInSet_eq_twoRowAlpha {n k i : ℕ} (hk : 2 * k ≤ n) (hi : 2 * i ≤ n) :
    (Fintype.card { P : NLP n k // ∀ j ∈ oddPeakBlocks P, j.1 < n / 2 - i } : ℚ) =
      twoRowAlpha n (k : ℤ) i := by
  rcases Nat.even_or_odd' n with ⟨ℓ, rfl | rfl⟩
  · have hl := (lem_convol_binom_type ℓ k i (by omega) (by omega)).symm
    rwa [show ℓ - i = 2 * ℓ / 2 - i by omega] at hl
  · have hl := (lem_convol_binom_type_odd ℓ k i (by omega) (by omega)).symm
    rwa [show ℓ - i = (2 * ℓ + 1) / 2 - i by omega] at hl

/-- Identification of the total generalized Dyck path count `Fintype.card (NLP n k)` with
`twoRowAlpha n k 0` when `2 * k ≤ n`. -/
theorem card_NLP_eq_twoRowAlpha_zero {n k : ℕ} (hk : 2 * k ≤ n) :
    (Fintype.card (NLP n k) : ℚ) = twoRowAlpha n (k : ℤ) 0 := by
  rw [← card_twoRow_syt_eq_card_NLP n k hk, twoRowAlpha_nat hk (Nat.zero_le n), alpha_zero,
    TauCeti.spechtChar_one, TauCeti.finrank_spechtModule]
  rfl

/-- **Probabilistic lattice-path ratio monotonicity** (`lem:prob_interpret_paths`):
for `1 ≤ n`, `i ≤ (n - 1) / 2`, and `2 * (k + 1) ≤ n`, the fraction of paths in `NLP n k`
whose odd-height peaks all lie in $D_{\lfloor n/2 \rfloor - i}$ (0-based block index
`j.1 < n / 2 - i`) weakly decreases as `k` increases to `k + 1`. -/
theorem lem_prob_interpret_paths (n k i : ℕ) (hn : 1 ≤ n) (hi : i ≤ (n - 1) / 2)
    (hk : 2 * (k + 1) ≤ n) :
    (Fintype.card { P : NLP n (k + 1) // ∀ j ∈ oddPeakBlocks P, j.1 < n / 2 - i } : ℚ) /
        (Fintype.card (NLP n (k + 1)) : ℚ) ≤
      (Fintype.card { P : NLP n k // ∀ j ∈ oddPeakBlocks P, j.1 < n / 2 - i } : ℚ) /
        (Fintype.card (NLP n k) : ℚ) := by
  have hi2 : 2 * i < n := by omega
  rw [card_NLP_oddPeakInSet_eq_twoRowAlpha hk hi2.le,
    card_NLP_oddPeakInSet_eq_twoRowAlpha (by omega : 2 * k ≤ n) hi2.le,
    card_NLP_eq_twoRowAlpha_zero hk,
    card_NLP_eq_twoRowAlpha_zero (by omega : 2 * k ≤ n), Nat.cast_add, Nat.cast_one]
  exact lem_inequality n k i (by omega) (by omega) hi2

private lemma card_twoRow_syt_oddDes_eq_card_NLP {n m : ℕ} (hm : 2 * m ≤ n) (r : ℕ) :
    Fintype.card { T : TauCeti.StandardYoungTableau
        (YoungDiagram.ofPartition (Nat.Partition.twoRow n m hm)) //
        ∀ j ∈ DualEquivalence.sytDes T,
          Odd (sytRowDiff hm T (j + 1)) → j < 2 * r } =
      Fintype.card { P : NLP n m // ∀ d ∈ oddPeakBlocks P, d.1 < r } := by
  refine Fintype.card_congr (Equiv.subtypeEquiv (sytToNLPEquiv n m hm) fun T ↦ ?_)
  constructor
  · intro hT d hd
    have hmem := (mem_sytDes_odd_iff_mem_oddPeakBlocks hm T (2 * d.1)).mpr ⟨d, rfl, hd⟩
    have hlt := hT (2 * d.1) hmem.1 hmem.2
    omega
  · intro hP j hj hodd
    obtain ⟨d, rfl, hd⟩ := (mem_sytDes_odd_iff_mem_oddPeakBlocks hm T j).mp ⟨hj, hodd⟩
    exact Nat.mul_lt_mul_of_pos_left (hP d hd) (by decide)

/-- **Probabilistic SYT descent-height monotonicity** (`lem:prob_interpret_syt`):
under 0-based SYT indexing, a descent `j ∈ DualEquivalence.sytDes T` (with `j` in row `0` and
`j + 1` in row `1`) corresponds to 1-based descent `j + 1 ∈ DES(T)` with row-difference
`sytRowDiff hm T (j + 1)`. When `sytRowDiff hm T (j + 1)` is odd, `j = 2 * d` is even and the
1-based block index `d + 1` lies in $D_{\lfloor n/2 \rfloor - i} = \{1, \dots, \lfloor n/2
\rfloor - i\}$ iff `j < 2 * (n / 2 - i)`. For `1 ≤ n`, `i ≤ (n - 1) / 2`, and `2 * (k + 1) ≤ n`,
the probability of this event over SYTs of shape `(n - k, k)` decreases from `k` to `k + 1`. -/
theorem lem_prob_interpret_syt (n k i : ℕ) (hn : 1 ≤ n) (hi : i ≤ (n - 1) / 2)
    (hk : 2 * (k + 1) ≤ n) :
    (Fintype.card { T : TauCeti.StandardYoungTableau
        (YoungDiagram.ofPartition (Nat.Partition.twoRow n (k + 1) hk)) //
        ∀ j ∈ DualEquivalence.sytDes T,
          Odd (sytRowDiff hk T (j + 1)) → j < 2 * (n / 2 - i) } : ℚ) /
      (TauCeti.standardCount (YoungDiagram.ofPartition (Nat.Partition.twoRow n (k + 1) hk)) : ℚ) ≤
    (Fintype.card { T : TauCeti.StandardYoungTableau
        (YoungDiagram.ofPartition (Nat.Partition.twoRow n k (by omega))) //
        ∀ j ∈ DualEquivalence.sytDes T,
          Odd (sytRowDiff (by omega) T (j + 1)) → j < 2 * (n / 2 - i) } : ℚ) /
      (TauCeti.standardCount
        (YoungDiagram.ofPartition (Nat.Partition.twoRow n k (by omega))) : ℚ) := by
  rw [card_twoRow_syt_oddDes_eq_card_NLP hk (n / 2 - i),
    card_twoRow_syt_oddDes_eq_card_NLP (by omega : 2 * k ≤ n) (n / 2 - i),
    card_twoRow_syt_eq_card_NLP n (k + 1) hk,
    card_twoRow_syt_eq_card_NLP n k (by omega)]
  exact lem_prob_interpret_paths n k i hn hi hk

end Papers.arxiv_2307_15985

end
