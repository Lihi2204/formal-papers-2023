module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ce Xu, Jianqiang Zhao, "On Some Unramified
   Families of Motivic Euler Sums", arXiv:2309.06925, https://arxiv.org/abs/2309.06925. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06925.SingleEulerSum

import PaperLib.NumberTheory.MultipleZeta.Duality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


/-!
# Sections 5--6: Base Cases $\ell = 1$ for $\{1, \overline{2}\}$ Families (`arXiv:2309.06925v1`)

This module establishes the $\ell = 1$ base cases of Subsections 5.1 and 6.1 in Ce Xu and
Jianqiang Zhao, *On some unramified families of motivic Euler sums* (`arXiv:2309.06925v1`).

## Main declarations

- `Papers.arxiv_2309_06925.ell_one_bar21_real`,
  `Papers.arxiv_2309_06925.ell_one_bar21_motivic`: unconditional $\ell = 1$ evaluations
  $8\,\zeta_{\mathrm{sh}}(\overline{2}, 1) = 5\,\zeta(3)$ and
  $8\,\zeta^{\mathfrak{m}}(\overline{2}, 1) = \zeta^{\mathfrak{m}}(3) - 2\,\zeta_1^{\mathfrak{m}}(2)
  = 5\,\zeta^{\mathfrak{m}}(3)$.
- `Papers.arxiv_2309_06925.ell_one_1_bar2_1_real_neg`: strict negativity
  $\zeta_{\mathrm{sh}}(1, \overline{2}, 1) < 0$ under standard Lean axioms.
- `Papers.arxiv_2309_06925.deriv_three_bar21bar2`,
  `Papers.arxiv_2309_06925.deriv_three_three_two`,
  `Papers.arxiv_2309_06925.deriv_three_two_three`,
  `Papers.arxiv_2309_06925.deriv_three_1_bar2_1`,
  `Papers.arxiv_2309_06925.deriv_three_1_3`: weight-$3$ derivation identities at $\ell = 1$.
- `Papers.arxiv_2309_06925.ell_one_bar21bar2_motivic`,
  `Papers.arxiv_2309_06925.ell_one_1_bar2_1_motivic`: conditional $\ell = 1$ base cases of
  `(1.5)` and `(1.7)` under `MultipleZeta.HiroseSatoAlternatingTwoOneConjecture`.

## Source correspondence

Corresponds to Subsections 5.1 and 6.1 of `main.tex`
(`arXiv:2309.06925v1`):
- Equation `(5.3)` (`\label{equ:ell=1bar21MotivicN}`): `ell_one_bar21_real`,
  `ell_one_bar21_motivic`
- Equation `(5.4)` (`\label{fig:bar21bar2Base}`): `deriv_three_bar21bar2`,
  `deriv_three_three_two`, `deriv_three_two_three`, `ell_one_bar21bar2_motivic`
- Equation `(6.2)` (`\label{equ:1bar21}`): `deriv_three_1_bar2_1`, `deriv_three_1_3`,
  `ell_one_1_bar2_1_motivic`

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_06925

open Filter Finset MultipleZeta PaperLib.MultipleZeta TensorProduct
open scoped Topology

section BaseCases

private lemma motivicEulerSum_neg_two_mul_zeta_one :
    motivicEulerSum 0 [.neg 2, .pos 1] =
      -motivicEulerSum 0 [.neg 1, .pos 2] - motivicEulerSum 0 [.neg 1, .neg 2] := by
  have hmul : motivicEulerSum 0 [.neg 2] * motivicZeta 1 = 0 := by
    rw [motivicZeta_one, mul_zero]
  rw [motivicEulerSum_eq_iterInt, motivicZeta_eq_iterInt, motivicIterInt_mul_eq_shuffle] at hmul
  have hw2 : eulerWord 0 [.neg 2] = [.neg, .zero] := by
    rw [eulerWord_zero_cons, eulerWord_zero_nil]; rfl
  have hz1 : zetaWord 1 = [.pos] := by
    rw [zetaWord_of_pos le_rfl, List.replicate_zero]
  rw [hw2, hz1] at hmul
  have hsh : List.shuffleWords ([LevelTwoLetter.neg, .zero]) [.pos] =
      [[.neg, .zero, .pos], [.neg, .pos, .zero], [.pos, .neg, .zero]] := by
    simp only [List.shuffleWords_cons_cons, List.shuffleWords_nil_left,
      List.shuffleWords_nil_right, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  rw [hsh] at hmul
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hmul
  have w1 : eulerWord 0 [.neg 1, .neg 2] = [.pos, .neg, .zero] := by
    rw [eulerWord_zero_cons, eulerWord_zero_cons, eulerWord_zero_nil]; rfl
  have w2 : eulerWord 0 [.neg 1, .pos 2] = [.neg, .pos, .zero] := by
    rw [eulerWord_zero_cons, eulerWord_zero_cons, eulerWord_zero_nil]; rfl
  have w3 : eulerWord 0 [.neg 2, .pos 1] = [.neg, .zero, .pos] := by
    rw [eulerWord_zero_cons, eulerWord_zero_cons, eulerWord_zero_nil]; rfl
  rw [← w1, ← w2, ← w3, ← motivicEulerSum_eq_iterInt, ← motivicEulerSum_eq_iterInt,
    ← motivicEulerSum_eq_iterInt] at hmul
  exact (eq_neg_of_add_eq_zero_left hmul).trans (by abel)

private lemma multipleHarmonic_two_one_pair_sum (N : ℕ) :
    multipleHarmonic (2 * N) [.pos 2, .neg 1] +
        multipleHarmonic (2 * N) [.neg 2, .neg 1] +
        multipleHarmonic (2 * N) [.pos 2, .pos 1] +
        multipleHarmonic (2 * N) [.neg 2, .pos 1] =
      (1 / 2 : ℝ) * multipleHarmonic N [.pos 2, .pos 1] := by
  rw [multipleHarmonic_def, multipleHarmonic_def, multipleHarmonic_def,
    multipleHarmonic_def, multipleHarmonic_def]
  dsimp only [List.length_cons, List.length_nil, Nat.zero_add]
  simp only [← Finset.sum_add_distrib]
  have hcomb :
      (∑ k : {k : Fin 2 → Fin (2 * N) // StrictAnti k},
        ((∏ i : Fin 2, ([SignedIndex.pos 2, .neg 1] : List SignedIndex)[i].sgn ^
            ((k.1 i : ℕ) + 1) /
          (((k.1 i : ℕ) + 1 : ℝ) ^
            ([SignedIndex.pos 2, .neg 1] : List SignedIndex)[i].abs)) +
          (∏ i : Fin 2, ([SignedIndex.neg 2, .neg 1] : List SignedIndex)[i].sgn ^
            ((k.1 i : ℕ) + 1) /
          (((k.1 i : ℕ) + 1 : ℝ) ^
            ([SignedIndex.neg 2, .neg 1] : List SignedIndex)[i].abs)) +
          (∏ i : Fin 2, ([SignedIndex.pos 2, .pos 1] : List SignedIndex)[i].sgn ^
            ((k.1 i : ℕ) + 1) /
          (((k.1 i : ℕ) + 1 : ℝ) ^
            ([SignedIndex.pos 2, .pos 1] : List SignedIndex)[i].abs)) +
          (∏ i : Fin 2, ([SignedIndex.neg 2, .pos 1] : List SignedIndex)[i].sgn ^
            ((k.1 i : ℕ) + 1) /
          (((k.1 i : ℕ) + 1 : ℝ) ^
            ([SignedIndex.neg 2, .pos 1] : List SignedIndex)[i].abs)))) =
      ∑ k : {k : Fin 2 → Fin (2 * N) // StrictAnti k},
        ((1 + (-1 : ℝ) ^ ((k.1 0 : ℕ) + 1)) * (1 + (-1 : ℝ) ^ ((k.1 1 : ℕ) + 1))) /
          ((((k.1 0 : ℕ) + 1 : ℝ) ^ 2) * ((k.1 1 : ℕ) + 1 : ℝ)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hn0 : ((k.1 0 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have hn1 : ((k.1 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have g01 : ([SignedIndex.pos 2, .neg 1] : List SignedIndex)[(0 : Fin 2)] = .pos 2 := rfl
    have g02 : ([SignedIndex.pos 2, .neg 1] : List SignedIndex)[(1 : Fin 2)] = .neg 1 := rfl
    have g11 : ([SignedIndex.neg 2, .neg 1] : List SignedIndex)[(0 : Fin 2)] = .neg 2 := rfl
    have g12 : ([SignedIndex.neg 2, .neg 1] : List SignedIndex)[(1 : Fin 2)] = .neg 1 := rfl
    have g21 : ([SignedIndex.pos 2, .pos 1] : List SignedIndex)[(0 : Fin 2)] = .pos 2 := rfl
    have g22 : ([SignedIndex.pos 2, .pos 1] : List SignedIndex)[(1 : Fin 2)] = .pos 1 := rfl
    have g31 : ([SignedIndex.neg 2, .pos 1] : List SignedIndex)[(0 : Fin 2)] = .neg 2 := rfl
    have g32 : ([SignedIndex.neg 2, .pos 1] : List SignedIndex)[(1 : Fin 2)] = .pos 1 := rfl
    simp only [Fin.prod_univ_two, Fin.isValue]
    rw [g01, g02, g11, g12, g21, g22, g31, g32]
    simp only [SignedIndex.pos_sgn, SignedIndex.pos_abs, SignedIndex.neg_sgn, SignedIndex.neg_abs,
      PNat.val_ofNat, one_pow, pow_one]
    field_simp
    ring
  rw [hcomb]
  let P : {k : Fin 2 → Fin (2 * N) // StrictAnti k} → Prop :=
    fun k ↦ Odd (k.1 0 : ℕ) ∧ Odd (k.1 1 : ℕ)
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
  have hzero :
      ∑ k ∈ Finset.univ.filter (fun k ↦ ¬ P k),
        ((1 + (-1 : ℝ) ^ ((k.1 0 : ℕ) + 1)) * (1 + (-1 : ℝ) ^ ((k.1 1 : ℕ) + 1))) /
          ((((k.1 0 : ℕ) + 1 : ℝ) ^ 2) * ((k.1 1 : ℕ) + 1 : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hnp : ¬ (Odd (k.1 0 : ℕ) ∧ Odd (k.1 1 : ℕ)) := (Finset.mem_filter.mp hk).2
    rw [not_and_or, Nat.not_odd_iff_even, Nat.not_odd_iff_even] at hnp
    rcases hnp with he | he
    · have h1 : (-1 : ℝ) ^ ((k.1 0 : ℕ) + 1) = -1 := by
        rw [pow_succ, he.neg_pow, one_pow, one_mul]
      rw [h1]; ring
    · have h1 : (-1 : ℝ) ^ ((k.1 1 : ℕ) + 1) = -1 := by
        rw [pow_succ, he.neg_pow, one_pow, one_mul]
      rw [h1]; ring
  rw [hzero, add_zero]
  let fEmb : {k : Fin 2 → Fin N // StrictAnti k} ↪ {k : Fin 2 → Fin (2 * N) // StrictAnti k} :=
    ⟨fun k ↦ ⟨fun i ↦ ⟨2 * (k.1 i : ℕ) + 1, by omega⟩, fun i j hij ↦ by
        exact Fin.mk_lt_mk.mpr (by have := k.2 hij; omega)⟩,
      fun k₁ k₂ h ↦ Subtype.ext (funext fun i ↦ Fin.ext (by
        have hi := congrArg (fun x ↦ ((x.1 i : Fin (2 * N)) : ℕ)) h
        dsimp only at hi
        omega))⟩
  have hmap : (Finset.univ : Finset {k : Fin 2 → Fin N // StrictAnti k}).map fEmb =
      Finset.univ.filter P := by
    ext k
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, P]
    constructor
    · rintro ⟨k', rfl⟩
      exact ⟨⟨(k'.1 0 : ℕ), rfl⟩, ⟨(k'.1 1 : ℕ), rfl⟩⟩
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      let g : Fin 2 → Fin N := ![⟨a, by omega⟩, ⟨b, by omega⟩]
      have hg : StrictAnti g := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp at hij ⊢
        have hk := k.2 (by decide : (0 : Fin 2) < 1)
        simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.mk_lt_mk]
        omega
      refine ⟨⟨g, hg⟩, Subtype.ext (funext fun i ↦ Fin.ext ?_)⟩
      fin_cases i
      · change 2 * a + 1 = (k.1 0 : ℕ); exact ha.symm
      · change 2 * b + 1 = (k.1 1 : ℕ); exact hb.symm
  rw [← hmap, Finset.sum_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : (-1 : ℝ) ^ (2 * (k.1 0 : ℕ) + 1 + 1) = 1 := by
    rw [show 2 * (k.1 0 : ℕ) + 1 + 1 = 2 * ((k.1 0 : ℕ) + 1) by omega,
      (even_two_mul _).neg_pow, one_pow]
  have h2 : (-1 : ℝ) ^ (2 * (k.1 1 : ℕ) + 1 + 1) = 1 := by
    rw [show 2 * (k.1 1 : ℕ) + 1 + 1 = 2 * ((k.1 1 : ℕ) + 1) by omega,
      (even_two_mul _).neg_pow, one_pow]
  have hn0 : ((k.1 0 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  have hn1 : ((k.1 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  have hk0 : ((fEmb k).1 0 : ℕ) = 2 * (k.1 0 : ℕ) + 1 := rfl
  have hk1 : ((fEmb k).1 1 : ℕ) = 2 * (k.1 1 : ℕ) + 1 := rfl
  have gp0 : ([SignedIndex.pos 2, .pos 1] : List SignedIndex)[(0 : Fin 2)] = .pos 2 := rfl
  have gp1 : ([SignedIndex.pos 2, .pos 1] : List SignedIndex)[(1 : Fin 2)] = .pos 1 := rfl
  rw [hk0, hk1, h1, h2]
  conv_rhs => rw [Fin.prod_univ_two]
  rw [gp0, gp1]
  simp only [SignedIndex.pos_sgn, SignedIndex.pos_abs, PNat.val_ofNat, one_pow, pow_one]
  push_cast
  field_simp
  ring

/-- Shuffle-regularized real evaluation $8\,\zeta_{\mathrm{sh}}(\overline{2}, 1) = 5\,\zeta(3)$. -/
theorem ell_one_bar21_real :
    (8 : ℝ) * ascEulerSumReg 0 [.neg 2, .pos 1] = (5 : ℝ) * mzv [3] := by
  have hper := congrArg motivicPeriod motivicEulerSum_neg_two_mul_zeta_one
  rw [motivicPeriod_eulerSum, map_sub, map_neg, motivicPeriod_eulerSum,
    motivicPeriod_eulerSum,
    ascEulerSumReg_zero_of_admissible (s := [.neg 1, .pos 2])
      ((isAdmissibleEuler_iff _).mpr (by decide)),
    ascEulerSumReg_zero_of_admissible (s := [.neg 1, .neg 2])
      ((isAdmissibleEuler_iff _).mpr (by decide))] at hper
  have h2N : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
    tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b, fun n hn ↦ by omega⟩
  have hev1 := (tendsto_multipleHarmonic (s := [.pos 2, .neg 1]) (fun _ ↦ by simp)).comp h2N
  have hev2 := (tendsto_multipleHarmonic (s := [.neg 2, .neg 1]) (fun _ ↦ by simp)).comp h2N
  have hev3 := (tendsto_multipleHarmonic (s := [.pos 2, .pos 1]) (fun _ ↦ by simp)).comp h2N
  have hev4 := (tendsto_multipleHarmonic (s := [.neg 2, .pos 1]) (fun _ ↦ by simp)).comp h2N
  have hrhs := (tendsto_multipleHarmonic (s := [.pos 2, .pos 1]) (fun _ ↦ by simp)).const_mul
    (1 / 2 : ℝ)
  have hevSum := ((hev1.add hev2).add hev3).add hev4
  have hcongr : (fun N : ℕ ↦
        multipleHarmonic (2 * N) [.pos 2, .neg 1] +
          multipleHarmonic (2 * N) [.neg 2, .neg 1] +
          multipleHarmonic (2 * N) [.pos 2, .pos 1] +
          multipleHarmonic (2 * N) [.neg 2, .pos 1]) =
      (fun N : ℕ ↦ (1 / 2 : ℝ) * multipleHarmonic N [.pos 2, .pos 1]) :=
    funext multipleHarmonic_two_one_pair_sum
  have hl1 : eulerSum [.pos 2, .neg 1] = ascEulerSum [.neg 1, .pos 2] := by
    rw [ascEulerSum_def]; rfl
  have hl2 : eulerSum [.neg 2, .neg 1] = ascEulerSum [.neg 1, .neg 2] := by
    rw [ascEulerSum_def]; rfl
  have hl3 : eulerSum [.pos 2, .pos 1] = ascEulerSum [.pos 1, .pos 2] := by
    rw [ascEulerSum_def]; rfl
  have hl4 : eulerSum [.neg 2, .pos 1] = ascEulerSum [.pos 1, .neg 2] := by
    rw [ascEulerSum_def]; rfl
  have hlim_eq := tendsto_nhds_unique (hevSum.congr (fun N ↦ congrFun hcongr N)) hrhs
  rw [← eulerSum_eq_tsum (s := [.pos 2, .neg 1]) (fun _ ↦ by simp),
    ← eulerSum_eq_tsum (s := [.neg 2, .neg 1]) (fun _ ↦ by simp),
    ← eulerSum_eq_tsum (s := [.pos 2, .pos 1]) (fun _ ↦ by simp),
    ← eulerSum_eq_tsum (s := [.neg 2, .pos 1]) (fun _ ↦ by simp),
    hl1, hl2, hl3, hl4] at hlim_eq
  have h12 : ascEulerSum [.pos 1, .pos 2] = mzv [3] := by
    have hk : ∀ c ∈ ([1, 2] : List ℕ), 1 ≤ c := by decide
    have hpos : ([.pos 1, .pos 2] : List SignedIndex) = SignedIndex.ofPosList [1, 2] hk := rfl
    rw [hpos, ascEulerSum_ofPosList hk (fun _ ↦ by simp), mzv_def,
      show ([1, 2] : List ℕ).reverse = [2, 1] by rfl, multipleZeta_two_one_eq_three,
      mzv_def, List.reverse_singleton]
  have h1n2 := zhao_one_neg_two_eval_one
  simp only [pow_one, List.replicate_one, List.flatten_cons, List.flatten_nil,
    List.append_nil] at h1n2
  linarith

/-- Motivic evaluation $8\,\zeta^{\mathfrak{m}}(\overline{2}, 1) =
\zeta^{\mathfrak{m}}(3) - 2\,\zeta_1^{\mathfrak{m}}(2) = 5\,\zeta^{\mathfrak{m}}(3)$. -/
theorem ell_one_bar21_motivic :
    (8 : ℚ) • motivicEulerSum 0 [.neg 2, .pos 1] =
      motivicZeta 3 - (2 : ℚ) • motivicMZV 1 [2] (by decide) ∧
    (8 : ℚ) • motivicEulerSum 0 [.neg 2, .pos 1] = (5 : ℚ) • motivicZeta 3 := by
  have hwtL : (8 : ℚ) • motivicEulerSum 0 [.neg 2, .pos 1] ∈ motivicWeightPiece 3 := by
    refine Submodule.smul_mem _ _ ?_
    have h := motivicEulerSum_mem_weightPiece 0 [.neg 2, .pos 1]
    simpa using h
  have hwtR : (5 : ℚ) • motivicZeta 3 ∈ motivicWeightPiece 3 :=
    Submodule.smul_mem _ _ (motivicZeta_mem_weightPiece 3)
  have heq5 : (8 : ℚ) • motivicEulerSum 0 [.neg 2, .pos 1] = (5 : ℚ) • motivicZeta 3 := by
    refine eq_of_motivicDeriv_eq_of_period_eq (by omega) hwtL hwtR ?_ ?_
    · intro r hodd hr
      have hr1 : r = 1 := by
        have := Nat.odd_iff.mp hodd
        omega
      subst hr1
      rw [map_smul, map_smul, lem_D1 (by decide), smul_zero, motivicZeta_eq_iterInt,
        zetaWord_eq_eulerWord (by omega), ← motivicEulerSum_eq_iterInt,
        lem_D1 (by decide), smul_zero]
    · rw [map_smul, map_smul, Rat.smul_def, Rat.smul_def, motivicPeriod_eulerSum,
        motivicPeriod_zeta (by omega)]
      exact_mod_cast ell_one_bar21_real
  have h5eq : motivicZeta 3 - (2 : ℚ) • motivicMZV 1 [2] (by decide) =
      (5 : ℚ) • motivicZeta 3 := by
    rw [motivicMZV_one_two_eq (by decide)]
    module
  exact ⟨heq5.trans h5eq.symm, heq5⟩

private lemma motivicEulerSum_1_neg2_1_eq :
    motivicEulerSum 0 [.pos 1, .neg 2, .pos 1] =
      -(motivicEulerSum 0 [.neg 1, .pos 1, .neg 2] +
        motivicEulerSum 0 [.neg 1, .neg 1, .neg 2] +
        motivicEulerSum 0 [.pos 1, .neg 1, .pos 2]) := by
  have hmul : motivicEulerSum 0 [.pos 1, .neg 2] * motivicZeta 1 = 0 := by
    rw [motivicZeta_one, mul_zero]
  rw [motivicEulerSum_eq_iterInt, motivicZeta_eq_iterInt, motivicIterInt_mul_eq_shuffle] at hmul
  have hw1 : eulerWord 0 [.pos 1, .neg 2] = [.neg, .neg, .zero] := by
    rw [eulerWord_zero_cons, eulerWord_zero_cons, eulerWord_zero_nil]; rfl
  have hz1 : zetaWord 1 = [.pos] := by
    rw [zetaWord_of_pos le_rfl, List.replicate_zero]
  rw [hw1, hz1] at hmul
  have hsh : List.shuffleWords ([LevelTwoLetter.neg, .neg, .zero]) [.pos] =
      [[.neg, .neg, .zero, .pos], [.neg, .neg, .pos, .zero],
       [.neg, .pos, .neg, .zero], [.pos, .neg, .neg, .zero]] := by
    simp only [List.shuffleWords_cons_cons, List.shuffleWords_nil_left,
      List.shuffleWords_nil_right, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  rw [hsh] at hmul
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hmul
  have e1 : eulerWord 0 [.neg 1, .pos 1, .neg 2] = [.pos, .neg, .neg, .zero] := by
    rw [eulerWord_zero_cons, eulerWord_zero_cons, eulerWord_zero_cons, eulerWord_zero_nil]; rfl
  have e2 : eulerWord 0 [.neg 1, .neg 1, .neg 2] = [.neg, .pos, .neg, .zero] := by
    rw [eulerWord_zero_cons, eulerWord_zero_cons, eulerWord_zero_cons, eulerWord_zero_nil]; rfl
  have e3 : eulerWord 0 [.pos 1, .neg 1, .pos 2] = [.neg, .neg, .pos, .zero] := by
    rw [eulerWord_zero_cons, eulerWord_zero_cons, eulerWord_zero_cons, eulerWord_zero_nil]; rfl
  have e4 : eulerWord 0 [.pos 1, .neg 2, .pos 1] = [.neg, .neg, .zero, .pos] := by
    rw [eulerWord_zero_cons, eulerWord_zero_cons, eulerWord_zero_cons, eulerWord_zero_nil]; rfl
  rw [← e1, ← e2, ← e3, ← e4, ← motivicEulerSum_eq_iterInt, ← motivicEulerSum_eq_iterInt,
    ← motivicEulerSum_eq_iterInt, ← motivicEulerSum_eq_iterInt] at hmul
  exact (eq_neg_of_add_eq_zero_left hmul).trans (by abel)

private noncomputable def sA (N : ℕ) : ℝ :=
  ∑ m ∈ Finset.Ico 1 N, if Even m then
    ((2 : ℝ) / m) * ∑ j ∈ Finset.Ico 1 m, (-1 : ℝ) ^ j / (j : ℝ)
  else 0

private noncomputable def sB (N : ℕ) : ℝ :=
  ∑ m ∈ Finset.Ico 2 N, ((-1 : ℝ) ^ m / (m : ℝ)) * ∑ j ∈ Finset.Ico 1 m, (1 : ℝ) / (j : ℝ)

private lemma sA_succ_odd (k : ℕ) : sA (2 * k + 4) = sA (2 * k + 3) := by
  dsimp only [sA]
  rw [Finset.sum_Ico_succ_top (by omega)]
  have hne : ¬ Even (2 * k + 3) := Nat.not_even_iff_odd.mpr (by exact ⟨k + 1, by omega⟩)
  simp [hne]

private lemma sum_neg_one_pow_div_odd_nonpos (k : ℕ) :
    ∑ j ∈ Finset.Ico 1 (2 * k + 1), (-1 : ℝ) ^ j / (j : ℝ) ≤ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by omega,
      Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega)]
    have hpair : (-1 : ℝ) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) +
        (-1 : ℝ) ^ (2 * k + 1 + 1) / ((2 * k + 1 + 1 : ℕ) : ℝ) ≤ 0 := by
      rw [pow_succ, (even_two_mul k).neg_pow, one_pow, one_mul,
        show 2 * k + 1 + 1 = 2 * (k + 1) by omega, (even_two_mul _).neg_pow, one_pow, neg_div]
      have hlt : ((2 * k + 1 : ℕ) : ℝ) ≤ ((2 * (k + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * (k + 1))
      have hpos : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
      linarith [one_div_le_one_div_of_le hpos hlt]
    linarith

private lemma sum_neg_one_pow_div_nonpos (t : ℕ) :
    ∑ j ∈ Finset.Ico 1 (2 * t), (-1 : ℝ) ^ j / (j : ℝ) ≤ 0 := by
  cases t with
  | zero => simp
  | succ t =>
    rw [show 2 * (t + 1) = (2 * t + 1) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
    have h1 := sum_neg_one_pow_div_odd_nonpos t
    have h2 : (-1 : ℝ) ^ (2 * t + 1) / ((2 * t + 1 : ℕ) : ℝ) ≤ 0 := by
      rw [pow_succ, (even_two_mul t).neg_pow, one_pow, one_mul, neg_div]
      have hpos : (0 : ℝ) ≤ 1 / ((2 * t + 1 : ℕ) : ℝ) := by positivity
      linarith
    linarith

private lemma sA_le_neg_one {N : ℕ} (hN : 3 ≤ N) : sA N ≤ -1 := by
  dsimp only [sA]
  have h123 : Finset.Ico 1 N = {1, 2} ∪ Finset.Ico 3 N := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [h123, Finset.sum_union (by
    rw [Finset.disjoint_left]
    intro x hx hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_Ico] at hx2
    omega)]
  have h12 : ∑ m ∈ ({1, 2} : Finset ℕ), (if Even m then
        ((2 : ℝ) / m) * ∑ j ∈ Finset.Ico 1 m, (-1 : ℝ) ^ j / (j : ℝ) else 0) = -1 := by
    rw [Finset.sum_pair (by decide)]
    have h1 : ¬ Even 1 := by decide
    have h2 : Even 2 := by decide
    simp only [h1, ↓reduceIte, h2, zero_add]
    rw [show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton]
    norm_num
  have hrest : ∑ m ∈ Finset.Ico 3 N, (if Even m then
      ((2 : ℝ) / m) * ∑ j ∈ Finset.Ico 1 m, (-1 : ℝ) ^ j / (j : ℝ) else 0) ≤ 0 := by
    refine Finset.sum_nonpos fun m _ ↦ ?_
    split_ifs with hm
    · obtain ⟨t, rfl⟩ := hm
      rw [show t + t = 2 * t by omega]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sum_neg_one_pow_div_nonpos t)
    · exact le_rfl
  linarith

private lemma sB_pair_nonneg (t : ℕ) (ht : 2 ≤ t) :
    ((-1 : ℝ) ^ (2 * t) / ((2 * t : ℕ) : ℝ)) * ∑ j ∈ Finset.Ico 1 (2 * t), (1 : ℝ) / (j : ℝ) +
      ((-1 : ℝ) ^ (2 * t + 1) / ((2 * t + 1 : ℕ) : ℝ)) *
        ∑ j ∈ Finset.Ico 1 (2 * t + 1), (1 : ℝ) / (j : ℝ) ≥ 0 := by
  have hev : (-1 : ℝ) ^ (2 * t) = 1 := by rw [(even_two_mul t).neg_pow, one_pow]
  have hod : (-1 : ℝ) ^ (2 * t + 1) = -1 := by
    rw [pow_succ, (even_two_mul t).neg_pow, one_pow, one_mul]
  rw [hev, hod, Finset.sum_Ico_succ_top (by omega)]
  set H : ℝ := ∑ j ∈ Finset.Ico 1 (2 * t), (1 : ℝ) / (j : ℝ)
  have hH_ge : 1 ≤ H := by
    have h1mem : 1 ∈ Finset.Ico 1 (2 * t) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have hle := Finset.single_le_sum
      (fun j _ ↦ by positivity : ∀ j ∈ Finset.Ico 1 (2 * t), (0 : ℝ) ≤ 1 / (j : ℝ)) h1mem
    exact le_trans (by norm_num) hle
  have h2t : (0 : ℝ) < ((2 * t : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * t)
  have h2t1 : (0 : ℝ) < ((2 * t + 1 : ℕ) : ℝ) := by positivity
  rw [show ((2 * t + 1 : ℕ) : ℝ) = ((2 * t : ℕ) : ℝ) + 1 by push_cast; ring]
  have hid : (1 / ((2 * t : ℕ) : ℝ)) * H +
      (-1 / (((2 * t : ℕ) : ℝ) + 1)) * (H + 1 / ((2 * t : ℕ) : ℝ)) =
      (H - 1) / (((2 * t : ℕ) : ℝ) * (((2 * t : ℕ) : ℝ) + 1)) := by
    field_simp
    ring
  rw [hid]
  exact div_nonneg (sub_nonneg.mpr hH_ge) (by positivity)

private lemma sB_nonneg (N : ℕ) : 0 ≤ sB N := by
  dsimp only [sB]
  rcases le_or_gt N 3 with hle | hgt
  · rcases (by omega : N = 0 ∨ N = 1 ∨ N = 2 ∨ N = 3) with rfl | rfl | rfl | rfl
    · simp
    · simp
    · simp
    · rw [show Finset.Ico 2 3 = {2} by decide, Finset.sum_singleton]
      rw [show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton]
      norm_num
  · have h234 : Finset.Ico 2 N = {2, 3} ∪ Finset.Ico 4 N := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [h234, Finset.sum_union (by
      rw [Finset.disjoint_left]
      intro x hx hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_Ico] at hx2
      omega)]
    have h23_zero : ∑ m ∈ ({2, 3} : Finset ℕ),
        ((-1 : ℝ) ^ m / (m : ℝ)) * ∑ j ∈ Finset.Ico 1 m, (1 : ℝ) / (j : ℝ) = 0 := by
      rw [Finset.sum_pair (by decide)]
      rw [show Finset.Ico 1 2 = {1} by decide, show Finset.Ico 1 3 = {1, 2} by decide,
        Finset.sum_singleton, Finset.sum_pair (by decide)]
      norm_num
    rw [h23_zero, zero_add]
    have hrest : ∀ M : ℕ, 0 ≤ ∑ m ∈ Finset.Ico 4 (4 + M),
        ((-1 : ℝ) ^ m / (m : ℝ)) * ∑ j ∈ Finset.Ico 1 m, (1 : ℝ) / (j : ℝ) := by
      intro M
      induction M using Nat.strong_induction_on with
      | ind M ih =>
        cases M with
        | zero => simp
        | succ M' =>
          cases M' with
          | zero =>
            rw [show 4 + 1 = 5 by rfl, show Finset.Ico 4 5 = {4} by decide, Finset.sum_singleton]
            have h14 : (0 : ℝ) ≤ ∑ j ∈ (Finset.Ico 1 4 : Finset ℕ), (1 : ℝ) / (j : ℝ) :=
              Finset.sum_nonneg fun _ _ ↦ by positivity
            have hev4 : (-1 : ℝ) ^ 4 = 1 := by norm_num
            rw [hev4]
            positivity
          | succ M'' =>
            rcases Nat.even_or_odd' M'' with ⟨k, rfl | rfl⟩
            · rw [show 4 + (2 * k + 1 + 1) = 4 + 2 * k + 2 by omega,
                Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega)]
              have hp := sB_pair_nonneg (k + 2) (by omega)
              have h2k : 2 * (k + 2) = 4 + 2 * k := by omega
              rw [h2k] at hp
              have hrec := ih (2 * k) (by omega)
              linarith
            · rw [show 4 + ((2 * k + 1) + 1 + 1) = 4 + (2 * k + 2) + 1 by omega,
                Finset.sum_Ico_succ_top (by omega)]
              have hrec := ih (2 * k + 2) (by omega)
              have hev : (-1 : ℝ) ^ (4 + (2 * k + 2)) = 1 := by
                rw [show 4 + (2 * k + 2) = 2 * (k + 3) by omega, (even_two_mul _).neg_pow,
                  one_pow]
              have hlast : 0 ≤ ((-1 : ℝ) ^ (4 + (2 * k + 2)) / ((4 + (2 * k + 2) : ℕ) : ℝ)) *
                  ∑ j ∈ (Finset.Ico 1 (4 + (2 * k + 2)) : Finset ℕ), (1 : ℝ) / (j : ℝ) := by
                rw [hev]
                refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
              linarith
    simpa [Nat.add_sub_cancel' (by omega : 4 ≤ N)] using hrest (N - 4)

private lemma multipleHarmonic_1_neg2_1_pair_sum (M : ℕ) :
    multipleHarmonic M [.neg 2, .pos 1, .neg 1] +
        multipleHarmonic M [.neg 2, .neg 1, .neg 1] +
        multipleHarmonic M [.pos 2, .neg 1, .pos 1] =
      ∑ n ∈ Finset.Ico 1 (M + 1),
        (((-1 : ℝ) ^ n * sA n + sB n) / ((n : ℝ) ^ 2)) := by
  rw [multipleHarmonic_def, multipleHarmonic_def, multipleHarmonic_def]
  dsimp only [List.length_cons, List.length_nil, Nat.zero_add]
  simp only [← Finset.sum_add_distrib]
  have hstep :
      (∑ k : {k : Fin 3 → Fin M // StrictAnti k},
        ((∏ i : Fin 3, ([SignedIndex.neg 2, .pos 1, .neg 1] : List SignedIndex)[i].sgn ^
              ((k.1 i : ℕ) + 1) /
            (((k.1 i : ℕ) + 1 : ℝ) ^
              ([SignedIndex.neg 2, .pos 1, .neg 1] : List SignedIndex)[i].abs)) +
          (∏ i : Fin 3, ([SignedIndex.neg 2, .neg 1, .neg 1] : List SignedIndex)[i].sgn ^
              ((k.1 i : ℕ) + 1) /
            (((k.1 i : ℕ) + 1 : ℝ) ^
              ([SignedIndex.neg 2, .neg 1, .neg 1] : List SignedIndex)[i].abs)) +
          (∏ i : Fin 3, ([SignedIndex.pos 2, .neg 1, .pos 1] : List SignedIndex)[i].sgn ^
              ((k.1 i : ℕ) + 1) /
            (((k.1 i : ℕ) + 1 : ℝ) ^
              ([SignedIndex.pos 2, .neg 1, .pos 1] : List SignedIndex)[i].abs)))) =
      ∑ k : {k : Fin 3 → Fin M // StrictAnti k},
        (((-1 : ℝ) ^ ((k.1 0 : ℕ) + 1) * (1 + (-1 : ℝ) ^ ((k.1 1 : ℕ) + 1)) *
              (-1 : ℝ) ^ ((k.1 2 : ℕ) + 1) +
            (-1 : ℝ) ^ ((k.1 1 : ℕ) + 1)) /
          ((((k.1 0 : ℕ) + 1 : ℝ) ^ 2) * ((k.1 1 : ℕ) + 1 : ℝ) * ((k.1 2 : ℕ) + 1 : ℝ))) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hn0 : ((k.1 0 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have hn1 : ((k.1 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have hn2 : ((k.1 2 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have g00 : ([SignedIndex.neg 2, .pos 1, .neg 1] : List SignedIndex)[(0 : Fin 3)] = .neg 2 := rfl
    have g01 : ([SignedIndex.neg 2, .pos 1, .neg 1] : List SignedIndex)[(1 : Fin 3)] = .pos 1 := rfl
    have g02 : ([SignedIndex.neg 2, .pos 1, .neg 1] : List SignedIndex)[(2 : Fin 3)] = .neg 1 := rfl
    have g10 : ([SignedIndex.neg 2, .neg 1, .neg 1] : List SignedIndex)[(0 : Fin 3)] = .neg 2 := rfl
    have g11 : ([SignedIndex.neg 2, .neg 1, .neg 1] : List SignedIndex)[(1 : Fin 3)] = .neg 1 := rfl
    have g12 : ([SignedIndex.neg 2, .neg 1, .neg 1] : List SignedIndex)[(2 : Fin 3)] = .neg 1 := rfl
    have g20 : ([SignedIndex.pos 2, .neg 1, .pos 1] : List SignedIndex)[(0 : Fin 3)] = .pos 2 := rfl
    have g21 : ([SignedIndex.pos 2, .neg 1, .pos 1] : List SignedIndex)[(1 : Fin 3)] = .neg 1 := rfl
    have g22 : ([SignedIndex.pos 2, .neg 1, .pos 1] : List SignedIndex)[(2 : Fin 3)] = .pos 1 := rfl
    simp only [Fin.prod_univ_three, Fin.isValue]
    rw [g00, g01, g02, g10, g11, g12, g20, g21, g22]
    simp only [SignedIndex.pos_sgn, SignedIndex.pos_abs, SignedIndex.neg_sgn, SignedIndex.neg_abs,
      PNat.val_ofNat, one_pow, pow_one]
    field_simp
  rw [hstep]
  let e : {k : Fin 3 → Fin M // StrictAnti k} ≃
      (n : Fin M) × (m : Fin n) × (Fin m) :=
    { toFun := fun k ↦
        ⟨k.1 0,
          ⟨⟨k.1 1, k.2 (by decide : (0 : Fin 3) < 1)⟩,
            ⟨k.1 2, k.2 (by decide : (1 : Fin 3) < 2)⟩⟩⟩
      invFun := fun x ↦
        ⟨fun i ↦ match i with
          | 0 => x.1
          | 1 => ⟨x.2.1.1, lt_trans x.2.1.isLt x.1.isLt⟩
          | 2 => ⟨x.2.2.1, lt_trans x.2.2.isLt (lt_trans x.2.1.isLt x.1.isLt)⟩,
          fun i j hij ↦ by
            have h1 : (x.2.1 : ℕ) < (x.1 : ℕ) := x.2.1.isLt
            have h2 : (x.2.2 : ℕ) < (x.2.1 : ℕ) := x.2.2.isLt
            rcases i with ⟨i, hi⟩
            rcases j with ⟨j, hj⟩
            have hij' : i < j := hij
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
              rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
            all_goals first
              | omega
              | exact Fin.lt_def.mpr (lt_trans h2 h1)⟩
      left_inv := fun k ↦ Subtype.ext (funext fun i ↦ by fin_cases i <;> rfl)
      right_inv := fun ⟨n, m, j⟩ ↦ rfl }
  rw [← e.symm.sum_comp, Fintype.sum_sigma]
  have h_e : ∀ (n : Fin M) (x : (m : Fin n) × Fin m),
      (((-1 : ℝ) ^ (((e.symm ⟨n, x⟩).1 0 : ℕ) + 1) *
            (1 + (-1 : ℝ) ^ (((e.symm ⟨n, x⟩).1 1 : ℕ) + 1)) *
            (-1 : ℝ) ^ (((e.symm ⟨n, x⟩).1 2 : ℕ) + 1) +
          (-1 : ℝ) ^ (((e.symm ⟨n, x⟩).1 1 : ℕ) + 1)) /
        (((((e.symm ⟨n, x⟩).1 0 : ℕ) + 1 : ℝ) ^ 2) *
          (((e.symm ⟨n, x⟩).1 1 : ℕ) + 1 : ℝ) * (((e.symm ⟨n, x⟩).1 2 : ℕ) + 1 : ℝ))) =
        (((-1 : ℝ) ^ ((n : ℕ) + 1) * (1 + (-1 : ℝ) ^ ((x.1 : ℕ) + 1)) *
              (-1 : ℝ) ^ ((x.2 : ℕ) + 1) +
            (-1 : ℝ) ^ ((x.1 : ℕ) + 1)) /
          ((((n : ℕ) + 1 : ℝ) ^ 2) * ((x.1 : ℕ) + 1 : ℝ) * ((x.2 : ℕ) + 1 : ℝ))) := fun _ _ ↦ rfl
  simp_rw [h_e]
  have hshift :
      ∑ n : Fin M,
          ∑ x : (m : Fin n) × Fin m,
            (((-1 : ℝ) ^ ((n : ℕ) + 1) * (1 + (-1 : ℝ) ^ ((x.1 : ℕ) + 1)) *
                  (-1 : ℝ) ^ ((x.2 : ℕ) + 1) +
                (-1 : ℝ) ^ ((x.1 : ℕ) + 1)) /
              ((((n : ℕ) + 1 : ℝ) ^ 2) * ((x.1 : ℕ) + 1 : ℝ) * ((x.2 : ℕ) + 1 : ℝ))) =
        ∑ n ∈ Finset.Ico 1 (M + 1),
          (((-1 : ℝ) ^ n * sA n + sB n) / ((n : ℝ) ^ 2)) := by
    let eIco : Fin M ≃ Finset.Ico 1 (M + 1) :=
      { toFun := fun n ↦ ⟨(n : ℕ) + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
        invFun := fun n ↦ ⟨(n : ℕ) - 1, by have := Finset.mem_Ico.mp n.2; omega⟩
        left_inv := fun n ↦ Fin.ext (Nat.add_sub_cancel _ 1)
        right_inv := fun n ↦ Subtype.ext (Nat.sub_add_cancel (Finset.mem_Ico.mp n.2).1) }
    rw [← Equiv.sum_comp eIco.symm (fun n : Fin M ↦ ∑ x : (m : Fin n) × Fin m,
          (((-1 : ℝ) ^ ((n : ℕ) + 1) * (1 + (-1 : ℝ) ^ ((x.1 : ℕ) + 1)) *
                (-1 : ℝ) ^ ((x.2 : ℕ) + 1) +
              (-1 : ℝ) ^ ((x.1 : ℕ) + 1)) /
            ((((n : ℕ) + 1 : ℝ) ^ 2) * ((x.1 : ℕ) + 1 : ℝ) * ((x.2 : ℕ) + 1 : ℝ)))),
      ← Finset.sum_coe_sort (Finset.Ico 1 (M + 1))]
    refine Finset.sum_congr rfl fun ⟨n, hn⟩ _ ↦ ?_
    have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
    simp only [eIco, Equiv.coe_fn_symm_mk, Fin.val_mk, Nat.sub_add_cancel hn1]
    have hn_cast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn1
    rw [Fintype.sum_sigma]
    dsimp only
    simp_rw [hn_cast]
    rw [Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ ∑ j : Fin m,
      (((-1 : ℝ) ^ n * (1 + (-1 : ℝ) ^ (m + 1)) * (-1 : ℝ) ^ ((j : ℕ) + 1) +
          (-1 : ℝ) ^ (m + 1)) /
        (((n : ℝ) ^ 2) * ((m : ℝ) + 1) * ((j : ℕ) + 1 : ℝ))))]
    have h1 : ∀ m ∈ Finset.range (n - 1),
        ∑ j : Fin m,
          (((-1 : ℝ) ^ n * (1 + (-1 : ℝ) ^ (m + 1)) * (-1 : ℝ) ^ ((j : ℕ) + 1) +
              (-1 : ℝ) ^ (m + 1)) /
            (((n : ℝ) ^ 2) * ((m : ℝ) + 1) * ((j : ℕ) + 1 : ℝ))) =
        ((-1 : ℝ) ^ n * (if Even (m + 1) then
              ((2 : ℝ) / ((m + 1 : ℕ) : ℝ)) * ∑ j ∈ Finset.Ico 1 (m + 1), (-1 : ℝ) ^ j / (j : ℝ)
            else 0) +
          ((-1 : ℝ) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) *
            ∑ j ∈ Finset.Ico 1 (m + 1), (1 : ℝ) / (j : ℝ)) / ((n : ℝ) ^ 2) := by
      intro m _
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
        ((-1 : ℝ) ^ n * (1 + (-1 : ℝ) ^ (m + 1)) * (-1 : ℝ) ^ (j + 1) + (-1 : ℝ) ^ (m + 1)) /
          (((n : ℝ) ^ 2) * ((m : ℝ) + 1) * ((j : ℝ) + 1)))]
      let f0 : ℕ → ℝ := fun j ↦
        (-1 : ℝ) ^ n * (1 + (-1 : ℝ) ^ (m + 1)) * (-1 : ℝ) ^ (j + 1) / ((j + 1 : ℕ) : ℝ) +
          (-1 : ℝ) ^ (m + 1) / ((j + 1 : ℕ) : ℝ)
      have hterm : ∀ j : ℕ,
          ((-1 : ℝ) ^ n * (1 + (-1 : ℝ) ^ (m + 1)) * (-1 : ℝ) ^ (j + 1) +
              (-1 : ℝ) ^ (m + 1)) /
            (((n : ℝ) ^ 2) * ((m : ℝ) + 1) * ((j : ℝ) + 1)) =
          f0 j / (((n : ℝ) ^ 2) * ((m + 1 : ℕ) : ℝ)) := by
        intro j
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        have hm0 : (m : ℝ) + 1 ≠ 0 := by positivity
        have hj0 : (j : ℝ) + 1 ≠ 0 := by positivity
        dsimp only [f0]
        push_cast
        field_simp
      simp_rw [hterm, ← Finset.sum_div]
      have hsum_f0 : ∑ j ∈ Finset.range m, f0 j =
          (-1 : ℝ) ^ n * (1 + (-1 : ℝ) ^ (m + 1)) *
              (∑ j ∈ Finset.Ico 1 (m + 1), (-1 : ℝ) ^ j / (j : ℝ)) +
            (-1 : ℝ) ^ (m + 1) * (∑ j ∈ Finset.Ico 1 (m + 1), (1 : ℝ) / (j : ℝ)) := by
        dsimp only [f0]
        rw [Finset.sum_add_distrib]
        have hIco1 : ∑ j ∈ Finset.range m, (-1 : ℝ) ^ (j + 1) / ((j + 1 : ℕ) : ℝ) =
            ∑ j ∈ Finset.Ico 1 (m + 1), (-1 : ℝ) ^ j / (j : ℝ) := by
          refine Finset.sum_bij (fun j _ ↦ j + 1)
            (fun j hj ↦ Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
            (fun _ _ _ _ h ↦ by omega)
            (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega),
              Nat.sub_add_cancel (Finset.mem_Ico.mp hj).1⟩)
            (fun _ _ ↦ rfl)
        have hIco2 : ∑ j ∈ Finset.range m, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) =
            ∑ j ∈ Finset.Ico 1 (m + 1), (1 : ℝ) / (j : ℝ) := by
          refine Finset.sum_bij (fun j _ ↦ j + 1)
            (fun j hj ↦ Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
            (fun _ _ _ _ h ↦ by omega)
            (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega),
              Nat.sub_add_cancel (Finset.mem_Ico.mp hj).1⟩)
            (fun _ _ ↦ rfl)
        have h1' : ∑ j ∈ Finset.range m,
            (-1 : ℝ) ^ n * (1 + (-1 : ℝ) ^ (m + 1)) * (-1 : ℝ) ^ (j + 1) / ((j + 1 : ℕ) : ℝ) =
            (-1 : ℝ) ^ n * (1 + (-1 : ℝ) ^ (m + 1)) *
              ∑ j ∈ Finset.range m, (-1 : ℝ) ^ (j + 1) / ((j + 1 : ℕ) : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        have h2' : ∑ j ∈ Finset.range m, (-1 : ℝ) ^ (m + 1) / ((j + 1 : ℕ) : ℝ) =
            (-1 : ℝ) ^ (m + 1) * ∑ j ∈ Finset.range m, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        rw [h1', h2', hIco1, hIco2]
      rw [hsum_f0]
      split_ifs with hev
      · rw [hev.neg_pow, one_pow]
        ring
      · rw [(Nat.not_even_iff_odd.mp hev).neg_pow]
        ring
    rw [Finset.sum_congr rfl h1, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsA_eq : ∑ m ∈ Finset.range (n - 1), (if Even (m + 1) then
          ((2 : ℝ) / ((m + 1 : ℕ) : ℝ)) * ∑ j ∈ Finset.Ico 1 (m + 1), (-1 : ℝ) ^ j / (j : ℝ)
        else 0) = sA n := by
      dsimp only [sA]
      refine Finset.sum_bij (fun m _ ↦ m + 1)
        (fun m hm ↦ Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hm; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun m hm ↦ ⟨m - 1, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hm; omega),
          Nat.sub_add_cancel (Finset.mem_Ico.mp hm).1⟩)
        (fun _ _ ↦ rfl)
    have hsB_eq : ∑ m ∈ Finset.range (n - 1),
        ((-1 : ℝ) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) *
          ∑ j ∈ Finset.Ico 1 (m + 1), (1 : ℝ) / (j : ℝ) = sB n := by
      dsimp only [sB]
      cases hm : n - 1 with
      | zero =>
        have hn1' : n = 1 := by omega
        subst hn1'
        simp
      | succ k =>
        rw [Finset.sum_range_succ']
        have h0 : ∑ j ∈ Finset.Ico (1 : ℕ) (0 + 1), (1 : ℝ) / (j : ℝ) = 0 := by simp
        rw [h0, mul_zero, add_zero]
        refine Finset.sum_bij (fun m _ ↦ m + 2)
          (fun m hm' ↦ Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hm'; omega⟩)
          (fun _ _ _ _ h ↦ by omega)
          (fun m hm' ↦ ⟨m - 2, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hm'; omega),
            Nat.sub_add_cancel (Finset.mem_Ico.mp hm').1⟩)
          (fun _ _ ↦ rfl)
    rw [hsA_eq, hsB_eq]
  simpa only [e] using hshift

private lemma multipleHarmonic_1_neg2_1_lower (N : ℕ) :
    (5 / 48 : ℝ) ≤
      multipleHarmonic (2 * N + 4) [.neg 2, .pos 1, .neg 1] +
        multipleHarmonic (2 * N + 4) [.neg 2, .neg 1, .neg 1] +
        multipleHarmonic (2 * N + 4) [.pos 2, .neg 1, .pos 1] := by
  rw [multipleHarmonic_1_neg2_1_pair_sum]
  let term : ℕ → ℝ := fun n ↦ ((-1 : ℝ) ^ n * sA n + sB n) / ((n : ℝ) ^ 2)
  change (5 / 48 : ℝ) ≤ ∑ n ∈ Finset.Ico 1 (2 * N + 5), term n
  have h1234 : ∑ n ∈ (Finset.Ico 1 5 : Finset ℕ), term n = 5 / 48 := by
    have hsA1 : sA 1 = 0 := by simp [sA]
    have hsA2 : sA 2 = 0 := by
      rw [sA, show (Finset.Ico 1 2 : Finset ℕ) = {1} by decide, Finset.sum_singleton]
      simp only [show ¬ Even 1 by decide, ↓reduceIte]
    have hsA3 : sA 3 = -1 := by
      rw [sA, show (Finset.Ico 1 3 : Finset ℕ) = {1, 2} by decide,
        Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
      simp only [show ¬ Even 1 by decide, show Even 2 by decide, ↓reduceIte, zero_add,
        show (Finset.Ico 1 2 : Finset ℕ) = {1} by decide, Finset.sum_singleton]
      norm_num
    have hsA4 : sA 4 = -1 := (sA_succ_odd 0).trans hsA3
    have hsB1 : sB 1 = 0 := by simp [sB]
    have hsB2 : sB 2 = 0 := by simp [sB]
    have hsB3 : sB 3 = 1 / 2 := by
      rw [sB, show (Finset.Ico 2 3 : Finset ℕ) = {2} by decide, Finset.sum_singleton,
        show (Finset.Ico 1 2 : Finset ℕ) = {1} by decide, Finset.sum_singleton]
      norm_num
    have hsB4 : sB 4 = 0 := by
      rw [sB, show (Finset.Ico 2 4 : Finset ℕ) = {2, 3} by decide,
        Finset.sum_pair (by decide : (2 : ℕ) ≠ 3),
        show (Finset.Ico 1 2 : Finset ℕ) = {1} by decide,
        show (Finset.Ico 1 3 : Finset ℕ) = {1, 2} by decide,
        Finset.sum_singleton, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
      norm_num
    rw [show (Finset.Ico 1 5 : Finset ℕ) = {1, 2, 3, 4} by decide,
      Finset.sum_insert (by decide : 1 ∉ ({2, 3, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : 2 ∉ ({3, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : 3 ∉ ({4} : Finset ℕ)), Finset.sum_singleton]
    dsimp only [term]
    rw [hsA1, hsA2, hsA3, hsA4, hsB1, hsB2, hsB3, hsB4]
    norm_num
  have htail : 0 ≤ ∑ n ∈ Finset.Ico 5 (2 * N + 5), term n := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) + 5 = 2 * N + 5 + 1 + 1 by omega,
        Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega)]
      have hpair : 0 ≤ term (2 * (N + 1) + 3) + term (2 * (N + 1) + 4) := by
        dsimp only [term]
        have hsA := sA_le_neg_one (by omega : 3 ≤ 2 * (N + 1) + 3)
        have hseq := sA_succ_odd (N + 1)
        have hb1 := sB_nonneg (2 * (N + 1) + 3)
        have hb2 := sB_nonneg (2 * (N + 1) + 4)
        have hod : (-1 : ℝ) ^ (2 * (N + 1) + 3) = -1 := by
          rw [show 2 * (N + 1) + 3 = 2 * (N + 2) + 1 by omega, pow_succ,
            (even_two_mul _).neg_pow, one_pow, one_mul]
        have hev : (-1 : ℝ) ^ (2 * (N + 1) + 4) = 1 := by
          rw [show 2 * (N + 1) + 4 = 2 * (N + 3) by omega, (even_two_mul _).neg_pow, one_pow]
        rw [hod, hev, hseq]
        have hsq_nat : (2 * (N + 1) + 3) ^ 2 ≤ (2 * (N + 1) + 4) ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
        have hsq : ((2 * (N + 1) + 3 : ℕ) : ℝ) ^ 2 ≤ ((2 * (N + 1) + 4 : ℕ) : ℝ) ^ 2 := by
          exact_mod_cast hsq_nat
        have hpos1 : (0 : ℝ) < ((2 * (N + 1) + 3 : ℕ) : ℝ) ^ 2 := by positivity
        have hinv : (1 : ℝ) / ((2 * (N + 1) + 4 : ℕ) : ℝ) ^ 2 ≤
            (1 : ℝ) / ((2 * (N + 1) + 3 : ℕ) : ℝ) ^ 2 :=
          one_div_le_one_div_of_le hpos1 hsq
        have hdiff_nonneg : 0 ≤ -sA (2 * (N + 1) + 3) *
            ((1 : ℝ) / ((2 * (N + 1) + 3 : ℕ) : ℝ) ^ 2 -
              (1 : ℝ) / ((2 * (N + 1) + 4 : ℕ) : ℝ) ^ 2) :=
          mul_nonneg (by linarith) (sub_nonneg.mpr hinv)
        have hb1_nn : 0 ≤ sB (2 * (N + 1) + 3) / ((2 * (N + 1) + 3 : ℕ) : ℝ) ^ 2 := by positivity
        have hb2_nn : 0 ≤ sB (2 * (N + 1) + 4) / ((2 * (N + 1) + 4 : ℕ) : ℝ) ^ 2 := by positivity
        have hid :
            (-1 * sA (2 * (N + 1) + 3) + sB (2 * (N + 1) + 3)) /
                ((2 * (N + 1) + 3 : ℕ) : ℝ) ^ 2 +
              (1 * sA (2 * (N + 1) + 3) + sB (2 * (N + 1) + 4)) /
                ((2 * (N + 1) + 4 : ℕ) : ℝ) ^ 2 =
            -sA (2 * (N + 1) + 3) *
                ((1 : ℝ) / ((2 * (N + 1) + 3 : ℕ) : ℝ) ^ 2 -
                  (1 : ℝ) / ((2 * (N + 1) + 4 : ℕ) : ℝ) ^ 2) +
              sB (2 * (N + 1) + 3) / ((2 * (N + 1) + 3 : ℕ) : ℝ) ^ 2 +
              sB (2 * (N + 1) + 4) / ((2 * (N + 1) + 4 : ℕ) : ℝ) ^ 2 := by ring
        linarith
      have hterm1 : term (2 * N + 5) = term (2 * (N + 1) + 3) := by
        rw [show 2 * N + 5 = 2 * (N + 1) + 3 by omega]
      have hterm2 : term (2 * N + 5 + 1) = term (2 * (N + 1) + 4) := by
        rw [show 2 * N + 5 + 1 = 2 * (N + 1) + 4 by omega]
      linarith
  have hsplit : Finset.Ico 1 (2 * N + 5) = Finset.Ico 1 5 ∪ Finset.Ico 5 (2 * N + 5) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  rw [hsplit, Finset.sum_union (by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_Ico] at hx1 hx2; omega), h1234]
  linarith

/-- Strict negativity of $\zeta_{\mathrm{sh}}(1, \overline{2}, 1)$:
$\zeta_{\mathrm{sh}}(1, \overline{2}, 1) \le -5/48 < 0$. -/
theorem ell_one_1_bar2_1_real_neg :
    ascEulerSumReg 0 [.pos 1, .neg 2, .pos 1] < 0 := by
  have hper := congrArg motivicPeriod motivicEulerSum_1_neg2_1_eq
  rw [motivicPeriod_eulerSum, map_neg, map_add, map_add, motivicPeriod_eulerSum,
    motivicPeriod_eulerSum, motivicPeriod_eulerSum,
    ascEulerSumReg_zero_of_admissible (s := [.neg 1, .pos 1, .neg 2])
      ((isAdmissibleEuler_iff _).mpr (by decide)),
    ascEulerSumReg_zero_of_admissible (s := [.neg 1, .neg 1, .neg 2])
      ((isAdmissibleEuler_iff _).mpr (by decide)),
    ascEulerSumReg_zero_of_admissible (s := [.pos 1, .neg 1, .pos 2])
      ((isAdmissibleEuler_iff _).mpr (by decide))]
    at hper
  have hl1 : ascEulerSum [.neg 1, .pos 1, .neg 2] = eulerSum [.neg 2, .pos 1, .neg 1] := by
    rw [ascEulerSum_def]; rfl
  have hl2 : ascEulerSum [.neg 1, .neg 1, .neg 2] = eulerSum [.neg 2, .neg 1, .neg 1] := by
    rw [ascEulerSum_def]; rfl
  have hl3 : ascEulerSum [.pos 1, .neg 1, .pos 2] = eulerSum [.pos 2, .neg 1, .pos 1] := by
    rw [ascEulerSum_def]; rfl
  have hN : Tendsto (fun N : ℕ ↦ 2 * N + 4) atTop atTop :=
    tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b, fun n hn ↦ by omega⟩
  have h1 := (tendsto_multipleHarmonic (s := [.neg 2, .pos 1, .neg 1]) (fun _ ↦ by simp)).comp hN
  have h2 := (tendsto_multipleHarmonic (s := [.neg 2, .neg 1, .neg 1]) (fun _ ↦ by simp)).comp hN
  have h3 := (tendsto_multipleHarmonic (s := [.pos 2, .neg 1, .pos 1]) (fun _ ↦ by simp)).comp hN
  have hsum := (h1.add h2).add h3
  have hbound : (5 / 48 : ℝ) ≤
      (∑' k, eulerSumTerm [.neg 2, .pos 1, .neg 1] k) +
        (∑' k, eulerSumTerm [.neg 2, .neg 1, .neg 1] k) +
        (∑' k, eulerSumTerm [.pos 2, .neg 1, .pos 1] k) :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hsum
      (Eventually.of_forall multipleHarmonic_1_neg2_1_lower)
  rw [← eulerSum_eq_tsum (s := [.neg 2, .pos 1, .neg 1]) (fun _ ↦ by simp),
    ← eulerSum_eq_tsum (s := [.neg 2, .neg 1, .neg 1]) (fun _ ↦ by simp),
    ← eulerSum_eq_tsum (s := [.pos 2, .neg 1, .pos 1]) (fun _ ↦ by simp)] at hbound
  rw [hl1, hl2, hl3] at hper
  linarith

/-- Weight-$3$ coaction derivation:
$D_3 \zeta^{\mathfrak{m}}(\overline{2}, 1, \overline{2}) = -\frac{5}{16}\,
\zeta^{\mathfrak{l}}(3) \otimes \zeta^{\mathfrak{m}}(2)$. -/
theorem deriv_three_bar21bar2 :
    motivicDeriv 3 (motivicEulerSum 0 [.neg 2, .pos 1, .neg 2]) =
      (-5 / 16 : ℚ) • (motivicProjLie 3 (motivicZeta 3) ⊗ₜ[ℚ] motivicZeta 2) := by
  have hw : eulerWord 0 [.neg 2, .pos 1, .neg 2] = [.pos, .zero, .neg, .neg, .zero] := by
    rw [eulerWord_zero_cons, eulerWord_zero_cons, eulerWord_zero_cons, eulerWord_zero_nil]; rfl
  rw [motivicEulerSum_eq_iterInt, hw, motivicDeriv_iterInt_eq_sum (by decide : Odd 3),
    show ([LevelTwoLetter.pos, .zero, .neg, .neg, .zero] : List LevelTwoLetter).length + 1 - 3 =
      3 by decide,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add]
  have t0 : cutTerm 3 .zero [.pos, .zero, .neg, .neg, .zero] .pos 0 =
      motivicProjLie 3 (motivicEulerSum 0 [.neg 2, .pos 1]) ⊗ₜ[ℚ] motivicEulerSum 0 [.neg 2] := by
    rw [cutTerm_def, cutLeft_zero]
    have hs : cutSub [.pos, .zero, .neg, .neg, .zero] 3 0 = [.pos, .zero, .neg] := rfl
    have hr : cutRight .zero [.pos, .zero, .neg, .neg, .zero] .pos 3 0 = .neg := rfl
    have hq : cutQuot [.pos, .zero, .neg, .neg, .zero] 3 0 = [.neg, .zero] := rfl
    have hnegw : LevelTwoLetter.negateWord [.pos, .zero, .neg] = [.neg, .zero, .pos] := rfl
    have hw21 : eulerWord 0 [.neg 2, .pos 1] = [.neg, .zero, .pos] := by
      rw [eulerWord_zero_cons, eulerWord_zero_cons, eulerWord_zero_nil]; rfl
    have hw2 : eulerWord 0 [.neg 2] = [.neg, .zero] := by
      rw [eulerWord_zero_cons, eulerWord_zero_nil]; rfl
    rw [hs, hr, hq, motivicIterInt_zero_neg, hnegw, ← hw21, ← hw2,
      ← motivicEulerSum_eq_iterInt, ← motivicEulerSum_eq_iterInt]
  have t12 : cutTerm 3 .zero [.pos, .zero, .neg, .neg, .zero] .pos 1 +
      cutTerm 3 .zero [.pos, .zero, .neg, .neg, .zero] .pos 2 = 0 :=
    cutTerm_add_eq_zero_of_reverse (by decide : Odd 3) (by decide) rfl rfl rfl rfl
  rw [t0, add_assoc, t12, add_zero]
  have hbar2 : motivicEulerSum 0 [.neg 2] = (-1 / 2 : ℚ) • motivicZeta 2 := by
    obtain ⟨c, hc_sh, hc_eq⟩ := prop_singleES_even (s := 1) (d := 1) le_rfl le_rfl
    have hrep : List.replicate 1 (SignedIndex.ofNeg (by omega : 1 ≤ 2 * 1)) = [.neg 2] := rfl
    have hc_eq' : motivicEulerSum 0 [.neg 2] = c • motivicZeta 2 := by simpa [hrep] using hc_eq
    have hval : c = -1 / 2 := by
      rw [shenHeCoeff_one_one] at hc_sh
      have hcC : (c : ℂ) = ((-1 / 2 : ℚ) : ℂ) := by rw [hc_sh]; push_cast; ring
      exact Rat.cast_injective hcC
    rw [hc_eq', hval]
  have hbar21 : motivicEulerSum 0 [.neg 2, .pos 1] = (5 / 8 : ℚ) • motivicZeta 3 := by
    have h := ell_one_bar21_motivic.2
    calc motivicEulerSum 0 [.neg 2, .pos 1]
        = (1 / 8 : ℚ) • ((8 : ℚ) • motivicEulerSum 0 [.neg 2, .pos 1]) := by
          rw [smul_smul]; norm_num
      _ = (1 / 8 : ℚ) • ((5 : ℚ) • motivicZeta 3) := by rw [h]
      _ = (5 / 8 : ℚ) • motivicZeta 3 := by rw [smul_smul]; norm_num
  rw [hbar21, hbar2, map_smul, smul_tmul_smul]
  norm_num

/-- Weight-$3$ coaction derivation:
$D_3 \zeta^{\mathfrak{m}}(3, 2) = -2\,\zeta^{\mathfrak{l}}(3) \otimes \zeta^{\mathfrak{m}}(2)$. -/
theorem deriv_three_three_two :
    motivicDeriv 3 (motivicMZV 0 [3, 2] (by decide)) =
      (-2 : ℚ) • (motivicProjLie 3 (motivicZeta 3) ⊗ₜ[ℚ] motivicZeta 2) := by
  have hw : eulerWord 0 (SignedIndex.ofPosList [3, 2] (by decide)) =
      [.pos, .zero, .zero, .pos, .zero] := by
    rw [SignedIndex.ofPosList_cons, SignedIndex.ofPosList_cons, SignedIndex.ofPosList_nil,
      eulerWord_zero_cons, eulerWord_zero_cons, eulerWord_zero_nil]; rfl
  rw [motivicMZV_eq_eulerSum, motivicEulerSum_eq_iterInt, hw,
    motivicDeriv_iterInt_eq_sum (by decide : Odd 3),
    show ([LevelTwoLetter.pos, .zero, .zero, .pos, .zero] : List LevelTwoLetter).length + 1 - 3 =
      3 by decide,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add]
  have t01 : cutTerm 3 .zero [.pos, .zero, .zero, .pos, .zero] .pos 0 +
      cutTerm 3 .zero [.pos, .zero, .zero, .pos, .zero] .pos 1 = 0 :=
    cutTerm_add_eq_zero_of_reverse (by decide : Odd 3) (by decide) rfl rfl rfl rfl
  have t2 : cutTerm 3 .zero [.pos, .zero, .zero, .pos, .zero] .pos 2 =
      (-2 : ℚ) • (motivicProjLie 3 (motivicZeta 3) ⊗ₜ[ℚ] motivicZeta 2) := by
    rw [cutTerm_def]
    have hl : cutLeft .zero [.pos, .zero, .zero, .pos, .zero] .pos 2 = .zero := rfl
    have hs : cutSub [.pos, .zero, .zero, .pos, .zero] 3 2 = [.zero, .pos, .zero] := rfl
    have hr : cutRight .zero [.pos, .zero, .zero, .pos, .zero] .pos 3 2 = .pos := rfl
    have hq : cutQuot [.pos, .zero, .zero, .pos, .zero] 3 2 = [.pos, .zero] := rfl
    have hw12 : eulerWord 1 (SignedIndex.ofPosList [2] (by decide)) =
        [.zero, .pos, .zero] := by
      rw [eulerWord_eq_replicate_append, List.replicate_one, SignedIndex.ofPosList_cons,
        SignedIndex.ofPosList_nil, eulerWord_zero_cons, eulerWord_zero_nil]; rfl
    have hz2 : zetaWord 2 = [.pos, .zero] := by rw [zetaWord_of_pos (by omega)]; rfl
    rw [hl, hs, hr, hq, ← hw12, ← motivicEulerSum_eq_iterInt, ← motivicMZV_eq_eulerSum,
      ← hz2, ← motivicZeta_eq_iterInt, motivicProjLie_mzv_one_two_eq (by decide), smul_tmul']
  rw [t01, zero_add, t2]

/-- Weight-$3$ coaction derivation:
$D_3 \zeta^{\mathfrak{m}}(2, 3) = 3\,\zeta^{\mathfrak{l}}(3) \otimes \zeta^{\mathfrak{m}}(2)$. -/
theorem deriv_three_two_three :
    motivicDeriv 3 (motivicMZV 0 [2, 3] (by decide)) =
      (3 : ℚ) • (motivicProjLie 3 (motivicZeta 3) ⊗ₜ[ℚ] motivicZeta 2) := by
  have hw : eulerWord 0 (SignedIndex.ofPosList [2, 3] (by decide)) =
      [.pos, .zero, .pos, .zero, .zero] := by
    rw [SignedIndex.ofPosList_cons, SignedIndex.ofPosList_cons, SignedIndex.ofPosList_nil,
      eulerWord_zero_cons, eulerWord_zero_cons, eulerWord_zero_nil]; rfl
  rw [motivicMZV_eq_eulerSum, motivicEulerSum_eq_iterInt, hw,
    motivicDeriv_iterInt_eq_sum (by decide : Odd 3),
    show ([LevelTwoLetter.pos, .zero, .pos, .zero, .zero] : List LevelTwoLetter).length + 1 - 3 =
      3 by decide,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add]
  have t0 : cutTerm 3 .zero [.pos, .zero, .pos, .zero, .zero] .pos 0 = 0 := by
    rw [cutTerm_def]
    have hq : cutQuot [.pos, .zero, .pos, .zero, .zero] 3 0 = List.replicate 2 .zero := rfl
    rw [hq, motivicIterInt_replicate_eq_zero (by decide) LevelTwoLetter.isLevelOne_zero, tmul_zero]
  have t1 : cutTerm 3 .zero [.pos, .zero, .pos, .zero, .zero] .pos 1 =
      (2 : ℚ) • (motivicProjLie 3 (motivicZeta 3) ⊗ₜ[ℚ] motivicZeta 2) := by
    rw [cutTerm_def]
    have hl : cutLeft .zero [.pos, .zero, .pos, .zero, .zero] .pos 1 = .pos := rfl
    have hs : cutSub [.pos, .zero, .pos, .zero, .zero] 3 1 = [.zero, .pos, .zero] := rfl
    have hr : cutRight .zero [.pos, .zero, .pos, .zero, .zero] .pos 3 1 = .zero := rfl
    have hq : cutQuot [.pos, .zero, .pos, .zero, .zero] 3 1 = [.pos, .zero] := rfl
    have hw12 : eulerWord 1 (SignedIndex.ofPosList [2] (by decide)) =
        [.zero, .pos, .zero] := by
      rw [eulerWord_eq_replicate_append, List.replicate_one, SignedIndex.ofPosList_cons,
        SignedIndex.ofPosList_nil, eulerWord_zero_cons, eulerWord_zero_nil]; rfl
    have hz2 : zetaWord 2 = [.pos, .zero] := by rw [zetaWord_of_pos (by omega)]; rfl
    rw [hl, hs, hr, hq, motivicIterInt_pos_zero,
      show ([LevelTwoLetter.zero, .pos, .zero] : List LevelTwoLetter).length = 3 by decide,
      show ([LevelTwoLetter.zero, .pos, .zero] : List LevelTwoLetter).reverse =
        [.zero, .pos, .zero] by rfl,
      ← hw12, ← motivicEulerSum_eq_iterInt, ← motivicMZV_eq_eulerSum, ← hz2,
      ← motivicZeta_eq_iterInt, map_smul, motivicProjLie_mzv_one_two_eq (by decide),
      smul_smul, smul_tmul']
    norm_num
  have t2 : cutTerm 3 .zero [.pos, .zero, .pos, .zero, .zero] .pos 2 =
      motivicProjLie 3 (motivicZeta 3) ⊗ₜ[ℚ] motivicZeta 2 := by
    rw [cutTerm_def]
    have hl : cutLeft .zero [.pos, .zero, .pos, .zero, .zero] .pos 2 = .zero := rfl
    have hs : cutSub [.pos, .zero, .pos, .zero, .zero] 3 2 = [.pos, .zero, .zero] := rfl
    have hr : cutRight .zero [.pos, .zero, .pos, .zero, .zero] .pos 3 2 = .pos := rfl
    have hq : cutQuot [.pos, .zero, .pos, .zero, .zero] 3 2 = [.pos, .zero] := rfl
    have hz3 : zetaWord 3 = [.pos, .zero, .zero] := by rw [zetaWord_of_pos (by omega)]; rfl
    have hz2 : zetaWord 2 = [.pos, .zero] := by rw [zetaWord_of_pos (by omega)]; rfl
    rw [hl, hs, hr, hq, ← hz3, ← hz2, ← motivicZeta_eq_iterInt, ← motivicZeta_eq_iterInt]
  rw [t0, t1, t2, zero_add]
  conv_lhs =>
    arg 2
    rw [← one_smul ℚ (motivicProjLie 3 (motivicZeta 3) ⊗ₜ[ℚ] motivicZeta 2)]
  rw [← add_smul]
  norm_num

/-- Weight-$3$ coaction derivation:
$D_3 \zeta^{\mathfrak{m}}(1, \overline{2}, 1) = 0$. -/
theorem deriv_three_1_bar2_1 :
    motivicDeriv 3 (motivicEulerSum 0 [.pos 1, .neg 2, .pos 1]) = 0 := by
  have hw : eulerWord 0 [.pos 1, .neg 2, .pos 1] = [.neg, .neg, .zero, .pos] := by
    rw [eulerWord_zero_cons, eulerWord_zero_cons, eulerWord_zero_cons, eulerWord_zero_nil]; rfl
  rw [motivicEulerSum_eq_iterInt, hw, motivicDeriv_iterInt_eq_sum (by decide : Odd 3),
    show ([LevelTwoLetter.neg, .neg, .zero, .pos] : List LevelTwoLetter).length + 1 - 3 =
      2 by decide,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 : cutTerm 3 .zero [.neg, .neg, .zero, .pos] .pos 0 = 0 := by
    rw [cutTerm_def]
    have hq : cutQuot [.neg, .neg, .zero, .pos] 3 0 = [.pos] := rfl
    have hz1 : zetaWord 1 = [.pos] := by
      rw [zetaWord_of_pos le_rfl, List.replicate_zero]
    rw [hq, ← hz1, ← motivicZeta_eq_iterInt, motivicZeta_one, tmul_zero]
  have t1 : cutTerm 3 .zero [.neg, .neg, .zero, .pos] .pos 1 = 0 :=
    cutTerm_eq_zero_of_antisymm (by decide : Odd 3) (by decide) (by decide) (by decide)
  rw [t0, t1, add_zero]

/-- Weight-$3$ coaction derivation:
$D_3 \zeta^{\mathfrak{m}}(1, 3) = 0$. -/
theorem deriv_three_1_3 :
    motivicDeriv 3 (motivicMZV 0 [1, 3] (by decide)) = 0 := by
  have hw : eulerWord 0 (SignedIndex.ofPosList [1, 3] (by decide)) =
      [.pos, .pos, .zero, .zero] := by
    rw [SignedIndex.ofPosList_cons, SignedIndex.ofPosList_cons, SignedIndex.ofPosList_nil,
      eulerWord_zero_cons, eulerWord_zero_cons, eulerWord_zero_nil]; rfl
  rw [motivicMZV_eq_eulerSum, motivicEulerSum_eq_iterInt, hw,
    motivicDeriv_iterInt_eq_sum (by decide : Odd 3),
    show ([LevelTwoLetter.pos, .pos, .zero, .zero] : List LevelTwoLetter).length + 1 - 3 =
      2 by decide,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 : cutTerm 3 .zero [.pos, .pos, .zero, .zero] .pos 0 = 0 :=
    cutTerm_eq_zero_of_same_end (by decide) (by decide) (by decide)
  have t1 : cutTerm 3 .zero [.pos, .pos, .zero, .zero] .pos 1 = 0 :=
    cutTerm_eq_zero_of_same_end (by decide) (by decide) (by decide)
  rw [t0, t1, add_zero]

private lemma isAdmissible_ofPosList_pair {a b : ℕ} (hb : 2 ≤ b)
    (hk : ∀ c ∈ ([a, b] : List ℕ), 1 ≤ c) :
    IsAdmissibleEuler (SignedIndex.ofPosList [a, b] hk) := by
  rw [SignedIndex.ofPosList_cons, SignedIndex.ofPosList_cons, SignedIndex.ofPosList_nil,
    isAdmissibleEuler_cons (List.cons_ne_nil _ _), isAdmissibleEuler_singleton]
  intro h
  have h' := congrArg (fun x : SignedIndex ↦ (x.abs : ℕ)) h
  change b = 1 at h'
  omega

/-- Base case $\ell = 1$ under `MultipleZeta.HiroseSatoAlternatingTwoOneConjecture`:
$16\,\zeta^{\mathfrak{m}}(\overline{2}, 1, \overline{2}) =
-(\zeta^{\mathfrak{m}}(2, 3) - \zeta^{\mathfrak{m}}(3, 2))$. -/
theorem ell_one_bar21bar2_motivic (hconj : HiroseSatoAlternatingTwoOneConjecture) :
    (16 : ℚ) • motivicEulerSum 0 [.neg 2, .pos 1, .neg 2] =
      -(motivicMZV 0 [2, 3] (by decide) - motivicMZV 0 [3, 2] (by decide)) := by
  have hwtL : (16 : ℚ) • motivicEulerSum 0 [.neg 2, .pos 1, .neg 2] ∈
      motivicWeightPiece 5 := by
    refine Submodule.smul_mem _ _ ?_
    have h := motivicEulerSum_mem_weightPiece 0 [.neg 2, .pos 1, .neg 2]
    simpa using h
  have hwtR : -(motivicMZV 0 [2, 3] (by decide) -
      motivicMZV 0 [3, 2] (by decide)) ∈ motivicWeightPiece 5 := by
    refine Submodule.neg_mem _ (Submodule.sub_mem _ ?_ ?_)
    · rw [motivicMZV_eq_eulerSum]
      have h := motivicEulerSum_mem_weightPiece 0 (SignedIndex.ofPosList [2, 3] (by decide))
      simpa using h
    · rw [motivicMZV_eq_eulerSum]
      have h := motivicEulerSum_mem_weightPiece 0 (SignedIndex.ofPosList [3, 2] (by decide))
      simpa using h
  refine eq_of_motivicDeriv_eq_of_period_eq (by omega) hwtL hwtR ?_ ?_
  · intro r hodd hr
    have hr13 : r = 1 ∨ r = 3 := by
      have := Nat.odd_iff.mp hodd
      omega
    rcases hr13 with rfl | rfl
    · rw [map_smul, map_neg, map_sub, lem_D1 (by decide), smul_zero, motivicMZV_eq_eulerSum,
        motivicMZV_eq_eulerSum, lem_D1 (by decide), lem_D1 (by decide), sub_zero, neg_zero]
    · rw [map_smul, map_neg, map_sub, deriv_three_bar21bar2, deriv_three_two_three,
        deriv_three_three_two, smul_smul]
      module
  · have hreal := (hconj 1 le_rfl).1
    simp only [List.replicate_one, List.flatten_cons, List.flatten_nil, List.append_nil,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, one_mul,
      neg_one_mul, tsub_zero, Nat.sub_self, List.replicate_zero, List.cons_append,
      List.nil_append] at hreal
    rw [map_smul, map_neg, map_sub, Rat.smul_def, motivicPeriod_eulerSum,
      motivicMZV_eq_eulerSum, motivicMZV_eq_eulerSum, motivicPeriod_eulerSum,
      motivicPeriod_eulerSum,
      ascEulerSumReg_zero_of_admissible (s := [.neg 2, .pos 1, .neg 2])
        ((isAdmissibleEuler_iff _).mpr (by decide)),
      ascEulerSumReg_zero_of_admissible (s := SignedIndex.ofPosList [2, 3] (by decide))
        (isAdmissible_ofPosList_pair (by omega) (by decide)),
      ascEulerSumReg_zero_of_admissible (s := SignedIndex.ofPosList [3, 2] (by decide))
        (isAdmissible_ofPosList_pair (by omega) (by decide))]
    have h23 : ascEulerSum (SignedIndex.ofPosList [2, 3] (by decide)) = mzv [2, 3] :=
      ascEulerSum_ofPosList (by decide) (fun _ ↦ by simp)
    have h32 : ascEulerSum (SignedIndex.ofPosList [3, 2] (by decide)) = mzv [3, 2] :=
      ascEulerSum_ofPosList (by decide) (fun _ ↦ by simp)
    rw [h23, h32]
    norm_num at hreal ⊢
    linarith

/-- Base case $\ell = 1$ under `MultipleZeta.HiroseSatoAlternatingTwoOneConjecture`:
$4\,\zeta^{\mathfrak{m}}(1, \overline{2}, 1) = -3\,\zeta^{\mathfrak{m}}(1, 3)$. -/
theorem ell_one_1_bar2_1_motivic (hconj : HiroseSatoAlternatingTwoOneConjecture) :
    (4 : ℚ) • motivicEulerSum 0 [.pos 1, .neg 2, .pos 1] =
      (-3 : ℚ) • motivicMZV 0 [1, 3] (by decide) := by
  have hwtL : (4 : ℚ) • motivicEulerSum 0 [.pos 1, .neg 2, .pos 1] ∈ motivicWeightPiece 4 := by
    refine Submodule.smul_mem _ _ ?_
    have h := motivicEulerSum_mem_weightPiece 0 [.pos 1, .neg 2, .pos 1]
    simpa using h
  have hwtR : (-3 : ℚ) • motivicMZV 0 [1, 3] (by decide) ∈ motivicWeightPiece 4 := by
    refine Submodule.smul_mem _ _ ?_
    rw [motivicMZV_eq_eulerSum]
    have h := motivicEulerSum_mem_weightPiece 0 (SignedIndex.ofPosList [1, 3] (by decide))
    simpa using h
  refine eq_of_motivicDeriv_eq_of_period_eq (by omega) hwtL hwtR ?_ ?_
  · intro r hodd hr
    have hr13 : r = 1 ∨ r = 3 := by
      have := Nat.odd_iff.mp hodd
      omega
    rcases hr13 with rfl | rfl
    · rw [map_smul, map_smul, lem_D1 (by decide), smul_zero, motivicMZV_eq_eulerSum,
        lem_D1 (by decide), smul_zero]
    · rw [map_smul, map_smul, deriv_three_1_bar2_1, deriv_three_1_3, smul_zero, smul_zero]
  · have hreal := (hconj 1 le_rfl).2.1
    simp only [List.replicate_one, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.cons_append, List.nil_append] at hreal
    have hfilt : (Finset.range (1 + 1)).filter (fun a ↦ ¬ 2 ∣ (1 - a)) = {0} := by decide
    rw [hfilt, Finset.sum_singleton] at hreal
    simp only [List.replicate_zero, List.nil_append, List.cons_append] at hreal
    rw [map_smul, map_smul, Rat.smul_def, Rat.smul_def, motivicPeriod_eulerSum,
      motivicMZV_eq_eulerSum, motivicPeriod_eulerSum,
      ascEulerSumReg_zero_of_admissible (s := SignedIndex.ofPosList [1, 3] (by decide))
        (isAdmissible_ofPosList_pair (by omega) (by decide))]
    have h13 : ascEulerSum (SignedIndex.ofPosList [1, 3] (by decide)) = mzv [1, 3] :=
      ascEulerSum_ofPosList (by decide) (fun _ ↦ by simp)
    rw [h13]
    norm_num at hreal ⊢
    exact hreal

end BaseCases

end Papers.arxiv_2309_06925
