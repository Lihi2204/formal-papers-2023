module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yining Hu, "Algebraic automatic continued
   fractions in characteristic $2$ II", arXiv:2301.09958 (v1), https://arxiv.org/abs/2301.09958.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.AutomaticSequence.ThueMorse
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2301_09958.FamilyG
public import Papers.arxiv_2301_09958.FamilyGMatrix
public import Papers.arxiv_2301_09958.FamilyGRenorm
public import Papers.arxiv_2301_09958.FamilyP
public import Papers.arxiv_2301_09958.LaurentSeriesCF
public import Papers.arxiv_2301_09958.MvLaurentSeries
public import Papers.arxiv_2301_09958.WordFamilies

import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Worked Examples, Thue–Morse Substitution, and Proof Counterexamples

This module formalizes the worked examples and remaining corollaries of Yining Hu, *Algebraic
automatic continued fractions in characteristic $2$ II* (`arXiv:2301.09958v1`), together with
formal counterexamples witnessing the three proof-display discrepancies in Section 2 and the
exponent misprint in Section 3.1 Example 1, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2301.09958».thueMorseSubstWord`,
  `Papers.«arxiv-2301.09958».thueMorseSubst`,
  `Papers.«arxiv-2301.09958».thueMorseSubst_eq_seqG`,
  `Papers.«arxiv-2301.09958».isAlgebraic_cf_thueMorseSubst`: Thue–Morse word substitution
  $0 \mapsto u_0$, $1 \mapsto v_0$ (Remark 1.2), equivalence with $\mathcal{G}(u_0, v_0, 1^\infty)$,
  and algebraicity of degree at most $4$ over $\mathbb{F}_2(A)$.
- `Papers.«arxiv-2301.09958».isAlgebraic_cf_example1`,
  `Papers.«arxiv-2301.09958».isAlgebraic_cf_huThueMorse`,
  `Papers.«arxiv-2301.09958».example1_m3_eq`,
  `Papers.«arxiv-2301.09958».example1_m7_eq`,
  `Papers.«arxiv-2301.09958».example1_m7_typo_counterexample`,
  `Papers.«arxiv-2301.09958».diffSeq_huPeriodDoubling_prefix`: Section 3.1 Example 1, explicit
  matrix expansions ($m_3$, $m_7$, and the `d^4` misprint in $m_7$), and the initial prefix of
  $\sigma^{-1}(\mathbf{p})$.
- `Papers.«arxiv-2301.09958».ex2Control`,
  `Papers.«arxiv-2301.09958».isAlgebraic_cf_example2`,
  `Papers.«arxiv-2301.09958».isAlgebraic_cf_example2_fin2`,
  `Papers.«arxiv-2301.09958».example2_m4_eq`: Section 3.1 Example 2 for $\Upsilon = (011)^\infty$,
  step-1 reduction to $S(1/a)^2, S(1/b)^2$, matrix relation $(\diamondsuit)$, and algebraicity
  of degree at most $8$.
- `Papers.«arxiv-2301.09958».pdSeriesD_val_lt_two_pow_two_mul_counterexample`,
  `Papers.«arxiv-2301.09958».pd2H_counterexample`,
  `Papers.«arxiv-2301.09958».pd2Hj_counterexample`: standing-assumption counterexamples to the
  Section 2 proof-step bound $\mathrm{val}(d_j) \ge 2^{2j}$, the Section 2 Frobenius coefficient
  $\lambda / L_1$, and the $H_j$ ratio $L_{j+1} / L_1^{2^j}$ (for period $n = 2$ and
  non-palindromic $W_0 = [0, 1]$).

## Source correspondence

In `article3.tex` (`arXiv:2301.09958v1`):

- Subsection 1.2 Remark 1.2 (lines 287–299): initial prefix of $\sigma^{-1}(\mathbf{p})$ and
  algebraicity of continued fractions obtained by substituting finite words $u_0, v_0$ into the
  Thue–Morse sequence.
- Section 2 Lemma 2.3 proof (line 437) and Proof of Theorem 1.1 (`\label{eq:pd2H}`, lines
  465–469, and `\label{eq:pd2Hj}`, lines 480–482): valuation lower-bound counterexample,
  Frobenius coefficient counterexample, and $H_j$ ratio counterexample.
- Subsection 3.1 Example 1 (lines 505–561, `\label{eq:tmkey}`) and Example 2 (lines 565–613,
  `\label{eq:eg2key}`).
-/

public section

open scoped HahnSeries Matrix

namespace Papers.arxiv_2301_09958

section ThueMorseAndExample1

/-- Finite-prefix substitution replacing `false` (`0`) by `u₀` and `true` (`1`) by `v₀` across
the first `N` terms of `TauCeti.thueMorse`. -/
def thueMorseSubstWord {A : Type*} (u₀ v₀ : List A) (N : ℕ) : List A :=
  ((List.range N).map fun i ↦ if TauCeti.thueMorse i then v₀ else u₀).flatten

/-- Unfolding equation for `thueMorseSubstWord`. -/
theorem thueMorseSubstWord_def {A : Type*} (u₀ v₀ : List A) (N : ℕ) :
    thueMorseSubstWord u₀ v₀ N =
      ((List.range N).map fun i ↦ if TauCeti.thueMorse i then v₀ else u₀).flatten := by
  rfl

private theorem le_length_thueMorseSubstWord {A : Type*} {u₀ v₀ : List A} (hu₀ : u₀ ≠ [])
    (hv₀ : v₀ ≠ []) (N : ℕ) : N ≤ (thueMorseSubstWord u₀ v₀ N).length := by
  induction N with
  | zero => simp [thueMorseSubstWord]
  | succ N ih =>
    have hpos : 1 ≤ (if TauCeti.thueMorse N then v₀ else u₀).length := by
      cases TauCeti.thueMorse N
      · exact List.length_pos_iff.mpr hu₀
      · exact List.length_pos_iff.mpr hv₀
    rw [thueMorseSubstWord_def, List.range_succ, List.map_append, List.map_singleton,
      List.flatten_append, List.flatten_singleton, List.length_append]
    change N + 1 ≤ (thueMorseSubstWord u₀ v₀ N).length +
      (if TauCeti.thueMorse N then v₀ else u₀).length
    omega

/-- Strict length bound ensuring `thueMorseSubst u₀ v₀ hu₀ hv₀ m` is well-defined. -/
theorem lt_length_thueMorseSubstWord_succ {A : Type*} {u₀ v₀ : List A} (hu₀ : u₀ ≠ [])
    (hv₀ : v₀ ≠ []) (m : ℕ) : m < (thueMorseSubstWord u₀ v₀ (m + 1)).length :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (le_length_thueMorseSubstWord hu₀ hv₀ (m + 1))

private theorem thueMorseSubstWord_isPrefix_of_le {A : Type*} (u₀ v₀ : List A) {m n : ℕ}
    (h : m ≤ n) : thueMorseSubstWord u₀ v₀ m <+: thueMorseSubstWord u₀ v₀ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [thueMorseSubstWord_def, thueMorseSubstWord_def, List.range_add, List.map_append,
    List.flatten_append]
  exact List.prefix_append _ _

private theorem getElem_of_prefix {A : Type*} {u v : List A} (h : u <+: v) {m : ℕ}
    (hm : m < u.length) : v[m]'(hm.trans_le h.length_le) = u[m] := by
  rcases h with ⟨t, rfl⟩; exact List.getElem_append_left hm

/-- Infinite word obtained by substituting finite nonempty words `u₀` for `0` and `v₀` for `1`
in the Thue–Morse sequence `TauCeti.thueMorse` (Remark 1.2). -/
def thueMorseSubst {A : Type*} (u₀ v₀ : List A) (hu₀ : u₀ ≠ []) (hv₀ : v₀ ≠ []) (m : ℕ) : A :=
  (thueMorseSubstWord u₀ v₀ (m + 1))[m]'(lt_length_thueMorseSubstWord_succ hu₀ hv₀ m)

/-- Explicit definition of `thueMorseSubst` via `thueMorseSubstWord`. -/
theorem thueMorseSubst_def {A : Type*} (u₀ v₀ : List A) (hu₀ : u₀ ≠ []) (hv₀ : v₀ ≠ [])
    (m : ℕ) :
    thueMorseSubst u₀ v₀ hu₀ hv₀ m =
      (thueMorseSubstWord u₀ v₀ (m + 1))[m]'(lt_length_thueMorseSubstWord_succ hu₀ hv₀ m) := by
  rfl

/-- Substituting `0 ↦ u₀` and `1 ↦ v₀` in the Thue–Morse sequence coincides with the Family
$\mathcal{G}$ sequence `seqG u₀ v₀ (fun _ ↦ true)`. -/
theorem thueMorseSubst_eq_seqG {A : Type*} (u₀ v₀ : List A) (hu₀ : u₀ ≠ []) (hv₀ : v₀ ≠ []) :
    thueMorseSubst u₀ v₀ hu₀ hv₀ = seqG u₀ v₀ (fun _ ↦ true) hu₀ hv₀ := by
  funext m
  have hpref : thueMorseSubstWord u₀ v₀ (m + 1) <+: wordGU u₀ v₀ (fun _ ↦ true) (m + 1) := by
    rw [(wordGU_const_true_eq_thueMorse_subst u₀ v₀ (m + 1)).1]
    exact thueMorseSubstWord_isPrefix_of_le u₀ v₀ (Nat.lt_two_pow_self.le)
  rw [thueMorseSubst_def, seqG_def]
  exact (getElem_of_prefix hpref (lt_length_thueMorseSubstWord_succ hu₀ hv₀ m)).symm

/-- Remark 1.2 (`article3.tex` lines 295–298): replacing `0` and `1` in the Thue–Morse sequence
by any finite nonempty words `u₀, v₀ : List A` yields an algebraic continued fraction over
$\mathbb{F}_2(A)$ of degree at most $4$. -/
theorem isAlgebraic_cf_thueMorseSubst {A : Type*} [Finite A] (u₀ v₀ : List A) (hu₀ : u₀ ≠ [])
    (hv₀ : v₀ ≠ []) :
    IsAlgebraic (FractionRing (MvPolynomial A (ZMod 2)))
        (toSeriesFrac (cf (thueMorseSubst u₀ v₀ hu₀ hv₀))) ∧
      (minpoly (FractionRing (MvPolynomial A (ZMod 2)))
        (toSeriesFrac (cf (thueMorseSubst u₀ v₀ hu₀ hv₀)))).natDegree ≤ 4 := by
  rw [thueMorseSubst_eq_seqG]
  simpa only [show (2 : ℕ) ^ 2 = 4 by norm_num] using
    isAlgebraic_cf_seqG hu₀ hv₀ (k := 2) (by decide) (fun _ ↦ rfl) (by decide)

/-- Section 3.1 Example 1 (`article3.tex` lines 505–561): for any letters `a, b : A` over a
finite alphabet `A`, $\mathrm{CF}(\mathcal{G}([a], [b], 1^\infty))$ is algebraic over
$\mathbb{F}_2(A)$ of degree at most $4$. -/
theorem isAlgebraic_cf_example1 {A : Type*} [Finite A] (a b : A) :
    IsAlgebraic (FractionRing (MvPolynomial A (ZMod 2)))
        (toSeriesFrac (cf (seqG [a] [b] (fun _ ↦ true) (by simp) (by simp)))) ∧
      (minpoly (FractionRing (MvPolynomial A (ZMod 2)))
        (toSeriesFrac (cf (seqG [a] [b] (fun _ ↦ true) (by simp) (by simp))))).natDegree ≤ 4 := by
  rw [← thueMorseSubst_eq_seqG]
  exact isAlgebraic_cf_thueMorseSubst [a] [b] (by simp) (by simp)

/-- Specialization of Example 1 to the binary Thue–Morse sequence `huThueMorse`. -/
theorem isAlgebraic_cf_huThueMorse :
    IsAlgebraic (FractionRing (MvPolynomial (ZMod 2) (ZMod 2)))
        (toSeriesFrac (cf huThueMorse)) ∧
      (minpoly (FractionRing (MvPolynomial (ZMod 2) (ZMod 2)))
        (toSeriesFrac (cf huThueMorse))).natDegree ≤ 4 := by
  rw [huThueMorse_def]
  exact isAlgebraic_cf_example1 (0 : ZMod 2) 1

private lemma digitParity_two_true : digitParity [true, true] = false := by
  rw [← List.singleton_append, digitParity_concat, digitParity_singleton]; rfl

private lemma expE_two_true : expE [true, true] = 2 := by
  rw [← List.singleton_append, expE_concat, digitParity_concat, digitParity_singleton,
    expE_singleton]
  rfl

private lemma digitParity_true_false_true : digitParity [true, false, true] = false := by
  rw [show ([true, false, true] : List Bool) = ([true] ++ [false]) ++ [true] from rfl,
    digitParity_concat, digitParity_concat, digitParity_singleton]
  rfl

private lemma expE_true_false_true : expE [true, false, true] = 6 := by
  rw [show ([true, false, true] : List Bool) = ([true] ++ [false]) ++ [true] from rfl,
    expE_concat, digitParity_concat, digitParity_concat, digitParity_singleton,
    expE_concat, digitParity_concat, digitParity_singleton, expE_singleton]
  rfl

private lemma wordInvMat_traceR_coMat_units {A : Type*} [Finite A] {u v : List A}
    (hu : u ≠ []) (hv : v ≠ []) :
    let m₀ := wordInvMat u
    let w₀ := wordInvMat v
    traceR m₀ w₀ ∈ Set.range (ofMvPowerSeries (A := A)) ∧
      seriesVal (traceR m₀ w₀) = 0 ∧
      IsUnit (traceR m₀ w₀) ∧
      (coMat m₀ w₀).det ∈ Set.range (ofMvPowerSeries (A := A)) ∧
      seriesVal (coMat m₀ w₀).det = 0 ∧
      IsUnit (coMat m₀ w₀).det := by
  dsimp only
  set m₀ := wordInvMat u
  set w₀ := wordInvMat v
  have hm_props := wordInvMat_entries_mem_and_seriesVal (u ++ v)
  have hw_props := wordInvMat_entries_mem_and_seriesVal (v ++ u)
  have huv : u ++ v ≠ [] := List.append_ne_nil_of_left_ne_nil hu _
  have hvu : v ++ u ≠ [] := List.append_ne_nil_of_left_ne_nil hv _
  have hm1_eq : matM₁ m₀ w₀ = wordInvMat (u ++ v) := by rw [matM₁_def, wordInvMat_append]
  have hw1_eq : matW₁ m₀ w₀ = wordInvMat (v ++ u) := by rw [matW₁_def, wordInvMat_append]
  have hr_mem : traceR m₀ w₀ ∈ Set.range (ofMvPowerSeries (A := A)) := by
    rw [traceR_def, hm1_eq]
    rcases hm_props.1 0 0 with ⟨p0, hp0⟩; rcases hm_props.1 1 1 with ⟨p1, hp1⟩
    exact ⟨p0 + p1, by simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, hp0, hp1]⟩
  have h11_val : (1 : WithTop ℤ) ≤ seriesVal (wordInvMat (u ++ v) 1 1) :=
    hm_props.2.2.2 huv 1 1 (by decide)
  have hr_lt : seriesVal (wordInvMat (u ++ v) 0 0) < seriesVal (wordInvMat (u ++ v) 1 1) := by
    rw [hm_props.2.1]; exact lt_of_lt_of_le (by decide : (0 : WithTop ℤ) < 1) h11_val
  have hr_val : seriesVal (traceR m₀ w₀) = 0 := by
    simp only [traceR_def, hm1_eq, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    rw [seriesVal_add_eq_min_of_ne (ne_of_lt hr_lt), min_eq_left hr_lt.le, hm_props.2.1]
  have hr_u : IsUnit (traceR m₀ w₀) :=
    (isUnit_and_seriesVal_of_mem_range_ofMvPowerSeries hr_mem hr_val).1
  have hco_mem : ∀ i j, coMat m₀ w₀ i j ∈ Set.range (ofMvPowerSeries (A := A)) := fun i j ↦ by
    rw [coMat_def, hm1_eq, hw1_eq]
    rcases hm_props.1 i j with ⟨pm, hpm⟩; rcases hw_props.1 i j with ⟨pw, hpw⟩
    rcases hr_mem with ⟨pr, hpr⟩
    by_cases hij : i = j
    · subst hij
      exact ⟨pm + pw + pr, by
        simp only [Matrix.add_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq, map_add,
          hpm, hpw, hpr]⟩
    · exact ⟨pm + pw, by
        simp only [Matrix.add_apply, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij,
          add_zero, map_add, hpm, hpw]⟩
  have hco_det_mem : (coMat m₀ w₀).det ∈ Set.range (ofMvPowerSeries (A := A)) := by
    rw [Matrix.det_fin_two, CharTwo.sub_eq_add]
    rcases hco_mem 0 0 with ⟨p00, hp00⟩; rcases hco_mem 1 1 with ⟨p11, hp11⟩
    rcases hco_mem 0 1 with ⟨p01, hp01⟩; rcases hco_mem 1 0 with ⟨p10, hp10⟩
    exact ⟨p00 * p11 + p01 * p10, by simp [hp00, hp11, hp01, hp10]⟩
  have hco00_val : seriesVal (coMat m₀ w₀ 0 0) = 0 := by
    have heq : coMat m₀ w₀ 0 0 = wordInvMat (v ++ u) 0 0 + wordInvMat (u ++ v) 1 1 := by
      simp only [coMat_def, traceR_def, hm1_eq, hw1_eq, Matrix.add_apply, Matrix.scalar_apply,
        Matrix.diagonal_apply_eq, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
      calc wordInvMat (u ++ v) 0 0 + wordInvMat (v ++ u) 0 0 +
              (wordInvMat (u ++ v) 0 0 + wordInvMat (u ++ v) 1 1)
          = (wordInvMat (u ++ v) 0 0 + wordInvMat (u ++ v) 0 0) +
              (wordInvMat (v ++ u) 0 0 + wordInvMat (u ++ v) 1 1) := by ring
        _ = wordInvMat (v ++ u) 0 0 + wordInvMat (u ++ v) 1 1 := by
              rw [CharTwo.add_self_eq_zero, zero_add]
    have hlt : seriesVal (wordInvMat (v ++ u) 0 0) < seriesVal (wordInvMat (u ++ v) 1 1) := by
      rw [hw_props.2.1]; exact lt_of_lt_of_le (by decide : (0 : WithTop ℤ) < 1) h11_val
    rw [heq, seriesVal_add_eq_min_of_ne (ne_of_lt hlt), min_eq_left hlt.le, hw_props.2.1]
  have hco11_val : seriesVal (coMat m₀ w₀ 1 1) = 0 := by
    have hlt : seriesVal (wordInvMat (u ++ v) 0 0) < seriesVal (wordInvMat (v ++ u) 1 1) := by
      rw [hm_props.2.1]
      exact lt_of_lt_of_le (by decide : (0 : WithTop ℤ) < 1) (hw_props.2.2.2 hvu 1 1 (by decide))
    have heq : coMat m₀ w₀ 1 1 = wordInvMat (u ++ v) 0 0 + wordInvMat (v ++ u) 1 1 := by
      simp only [coMat_def, traceR_def, hm1_eq, hw1_eq, Matrix.add_apply, Matrix.scalar_apply,
        Matrix.diagonal_apply_eq, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
      calc wordInvMat (u ++ v) 1 1 + wordInvMat (v ++ u) 1 1 +
              (wordInvMat (u ++ v) 0 0 + wordInvMat (u ++ v) 1 1)
          = (wordInvMat (u ++ v) 1 1 + wordInvMat (u ++ v) 1 1) +
              (wordInvMat (u ++ v) 0 0 + wordInvMat (v ++ u) 1 1) := by ring
        _ = wordInvMat (u ++ v) 0 0 + wordInvMat (v ++ u) 1 1 := by
              rw [CharTwo.add_self_eq_zero, zero_add]
    rw [heq, seriesVal_add_eq_min_of_ne (ne_of_lt hlt), min_eq_left hlt.le, hm_props.2.1]
  have hco01_val : (1 : WithTop ℤ) ≤ seriesVal (coMat m₀ w₀ 0 1) := by
    have heq : coMat m₀ w₀ 0 1 = wordInvMat (u ++ v) 0 1 + wordInvMat (v ++ u) 0 1 := by
      simp [coMat_def, hm1_eq, hw1_eq, Matrix.scalar_apply]
    rw [heq]
    exact le_trans (le_min (hm_props.2.2.2 huv 0 1 (by decide))
      (hw_props.2.2.2 hvu 0 1 (by decide))) (min_seriesVal_le_seriesVal_add _ _)
  have hco10_val : (1 : WithTop ℤ) ≤ seriesVal (coMat m₀ w₀ 1 0) := by
    have heq : coMat m₀ w₀ 1 0 = wordInvMat (u ++ v) 1 0 + wordInvMat (v ++ u) 1 0 := by
      simp [coMat_def, hm1_eq, hw1_eq, Matrix.scalar_apply]
    rw [heq]
    exact le_trans (le_min (hm_props.2.2.2 huv 1 0 (by decide))
      (hw_props.2.2.2 hvu 1 0 (by decide))) (min_seriesVal_le_seriesVal_add _ _)
  have hco_det_val : seriesVal (coMat m₀ w₀).det = 0 := by
    rw [Matrix.det_fin_two, CharTwo.sub_eq_add]
    have h0011 : seriesVal (coMat m₀ w₀ 0 0 * coMat m₀ w₀ 1 1) = 0 := by
      rw [seriesVal_mul, hco00_val, hco11_val, add_zero]
    have h0110 : (2 : WithTop ℤ) ≤ seriesVal (coMat m₀ w₀ 0 1 * coMat m₀ w₀ 1 0) := by
      rw [seriesVal_mul]
      exact le_trans (by decide : (2 : WithTop ℤ) ≤ 1 + 1) (add_le_add hco01_val hco10_val)
    have hlt : seriesVal (coMat m₀ w₀ 0 0 * coMat m₀ w₀ 1 1) <
        seriesVal (coMat m₀ w₀ 0 1 * coMat m₀ w₀ 1 0) := by
      rw [h0011]; exact lt_of_lt_of_le (by decide : (0 : WithTop ℤ) < 2) h0110
    rw [seriesVal_add_eq_min_of_ne (ne_of_lt hlt), min_eq_left hlt.le, h0011]
  have hco_u : IsUnit (coMat m₀ w₀).det :=
    (isUnit_and_seriesVal_of_mem_range_ofMvPowerSeries hco_det_mem hco_det_val).1
  exact ⟨hr_mem, hr_val, hr_u, hco_det_mem, hco_det_val, hco_u⟩

/-- Example 1 key matrix identity (`\label{eq:tmkey}`, `article3.tex` line 522) specialized to
$m_0 = \mathrm{wordInvMat}\,[a]$ and $w_0 = \mathrm{wordInvMat}\,[b]$. -/
theorem example1_m3_eq {A : Type*} [Finite A] (a b : A) :
    let m₀ := wordInvMat [a]
    let w₀ := wordInvMat [b]
    let d := detD m₀ w₀
    let r := traceR m₀ w₀
    let coi := coInv m₀ w₀
    let l := scaleScalar m₀ w₀ [true, true]
    matM m₀ w₀ [true, true] =
      (matM₁ m₀ w₀ + d • coi + (d ^ 2 * Ring.inverse r) • coi ^ 2) * (l • 1) := by
  dsimp only
  set m₀ := wordInvMat [a]
  set w₀ := wordInvMat [b]
  obtain ⟨_, _, hr_u, _, _, hco_u⟩ :=
    wordInvMat_traceR_coMat_units (u := [a]) (v := [b]) (by simp) (by simp)
  have hl : scaleScalar m₀ w₀ [true, true] •
      (1 : Matrix (Fin 2) (Fin 2) ((ZMod 2)⟦A →₀ ℤ⟧)) =
      traceR m₀ w₀ • coMat m₀ w₀ ^ 2 := by
    rw [← scaleFactor_eq_scaleScalar_smul m₀ w₀ digitParity_two_true,
      scaleFactor_def, expE_two_true]
    simp
  rw [hl]
  exact matM_true_true_eq hr_u hco_u

private theorem matM_two_true_rep3_eq {R : Type*} [CommRing R] [CharP R 2]
    (m₀ w₀ : Matrix (Fin 2) (Fin 2) R)
    (hd_u : IsUnit (detD m₀ w₀)) (hr_u : IsUnit (traceR m₀ w₀))
    (hco_u : IsUnit (coMat m₀ w₀).det) :
    matM m₀ w₀ [true, true, true, true, true, true] =
      scaleScalar m₀ w₀ [true, true] ^ (1 + 4 + 16) •
        (matM₁ m₀ w₀ +
          (detD m₀ w₀ + detD m₀ w₀ ^ 4 * Ring.inverse (scaleScalar m₀ w₀ [true, true]) ^ 2 +
            detD m₀ w₀ ^ 16 * Ring.inverse (scaleScalar m₀ w₀ [true, true]) ^ (2 + 8)) •
              coInv m₀ w₀ +
          ((detD m₀ w₀ ^ 2 + detD m₀ w₀ ^ 8 * Ring.inverse (scaleScalar m₀ w₀ [true, true]) ^ 4 +
            detD m₀ w₀ ^ 32 * Ring.inverse (scaleScalar m₀ w₀ [true, true]) ^ (4 + 16)) *
              Ring.inverse (traceR m₀ w₀)) • coInv m₀ w₀ ^ 2) := by
  let s : List Bool := [true, true]
  have hs_len : 1 ≤ s.length := by decide
  have hs_even : digitParity s = false := digitParity_two_true
  have hs_last : s.getLast? = some true := by decide
  have hlem := matM_replicate_eq_bigL_smul_add_sum m₀ w₀ hd_u hr_u hco_u hs_len hs_even hs_last
    (i := 3) (by decide)
  change matM m₀ w₀ [true, true, true, true, true, true] = _ at hlem
  rw [hlem]
  have hsm0 : smallLIter m₀ w₀ s 0 = scaleScalar m₀ w₀ [true, true] := by
    rw [smallLIter_eq_pow m₀ w₀ hd_u hr_u hco_u hs_len hs_even hs_last 0]
    simp [s]
  have hsm1 : smallLIter m₀ w₀ s 1 = scaleScalar m₀ w₀ [true, true] ^ 4 := by
    rw [smallLIter_eq_pow m₀ w₀ hd_u hr_u hco_u hs_len hs_even hs_last 1]
    simp [s]
  have hsm2 : smallLIter m₀ w₀ s 2 = scaleScalar m₀ w₀ [true, true] ^ 16 := by
    rw [smallLIter_eq_pow m₀ w₀ hd_u hr_u hco_u hs_len hs_even hs_last 2]
    simp [s]
  have hL1 : bigL m₀ w₀ s 1 = scaleScalar m₀ w₀ [true, true] := by simp [bigL_succ, hsm0]
  have hL2 : bigL m₀ w₀ s 2 = scaleScalar m₀ w₀ [true, true] ^ (1 + 4) := by
    rw [bigL_succ, hL1, hsm1, ← pow_succ', add_comm 4 1]
  have hL3 : bigL m₀ w₀ s 3 = scaleScalar m₀ w₀ [true, true] ^ (1 + 4 + 16) := by
    rw [bigL_succ, hL2, hsm2, ← pow_add]
  have hq_c : ∀ (q j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ 2),
      Ring.inverse (bigL m₀ w₀ s q) • coeffCIter m₀ w₀ s q j =
        (Ring.inverse (bigL m₀ w₀ s q) • coeffCIter m₀ w₀ s q 1) ^ (2 ^ (j - 1)) *
          (coeffC m₀ w₀ s j * c₁Inv m₀ w₀ s ^ (2 ^ (j - 1))) := fun q j hj1 hj2 ↦
    (coeffCIter_mul_c₁Inv_pow m₀ w₀ hd_u hr_u hco_u hs_len hs_even hs_last hj1 hj2 q).2
  have hc1_0 : Ring.inverse (bigL m₀ w₀ s 0) • coeffCIter m₀ w₀ s 0 1 =
      detD m₀ w₀ • coInv m₀ w₀ := by
    simp [coeffCIter_def, coeffC_def, s]
  have hco43 : coInv m₀ w₀ ^ 4 * coMat m₀ w₀ ^ 3 = coInv m₀ w₀ := by
    have hc : coInv m₀ w₀ * coMat m₀ w₀ = 1 := coInv_mul_coMat m₀ w₀ hco_u
    calc coInv m₀ w₀ ^ 4 * coMat m₀ w₀ ^ 3
        = coInv m₀ w₀ * (coInv m₀ w₀ ^ 3 * coMat m₀ w₀ ^ 3) := by
          rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ', mul_assoc]
      _ = coInv m₀ w₀ * (coInv m₀ w₀ * coMat m₀ w₀) ^ 3 := by
          rw [← Commute.mul_pow (coInv_mul_coMat_comm m₀ w₀) 3]
      _ = coInv m₀ w₀ := by rw [hc, one_pow, mul_one]
  have hc1_1 : Ring.inverse (bigL m₀ w₀ s 1) • coeffCIter m₀ w₀ s 1 1 =
      (detD m₀ w₀ ^ 4 * Ring.inverse (scaleScalar m₀ w₀ [true, true]) ^ 2) • coInv m₀ w₀ := by
    have hstep := coeffCIter_one_succ_mul_c₁Inv_pow m₀ w₀ hd_u hr_u hco_u hs_len hs_even hs_last 0
    have hratio : Ring.inverse (scaleScalar m₀ w₀ s) •
        coeffC (renormPair s (m₀, w₀)).1 (renormPair s (m₀, w₀)).2 s 1 *
        c₁Inv m₀ w₀ s ^ (2 ^ s.length) =
        Ring.inverse (scaleScalar m₀ w₀ [true, true]) ^ 2 • coMat m₀ w₀ ^ 3 := by
      rw [hstep.2]; simp [s]
    have hmul : Ring.inverse (bigL m₀ w₀ s 1) • coeffCIter m₀ w₀ s 1 1 =
        (detD m₀ w₀ • coInv m₀ w₀) ^ 4 *
          (Ring.inverse (scaleScalar m₀ w₀ [true, true]) ^ 2 • coMat m₀ w₀ ^ 3) := by
      have h1 := hstep.1
      rw [hc1_0, hratio] at h1
      simpa [s] using h1
    rw [hmul, smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul, hco43]
  have hc1_2 : Ring.inverse (bigL m₀ w₀ s 2) • coeffCIter m₀ w₀ s 2 1 =
      (detD m₀ w₀ ^ 16 * Ring.inverse (scaleScalar m₀ w₀ [true, true]) ^ (2 + 8)) •
        coInv m₀ w₀ := by
    have hstep := coeffCIter_one_succ_mul_c₁Inv_pow m₀ w₀ hd_u hr_u hco_u hs_len hs_even hs_last 1
    have hratio : Ring.inverse (scaleScalar m₀ w₀ s) •
        coeffC (renormPair s (m₀, w₀)).1 (renormPair s (m₀, w₀)).2 s 1 *
        c₁Inv m₀ w₀ s ^ (2 ^ s.length) =
        Ring.inverse (scaleScalar m₀ w₀ [true, true]) ^ 2 • coMat m₀ w₀ ^ 3 := by
      rw [hstep.2]; simp [s]
    have hmul : Ring.inverse (bigL m₀ w₀ s 2) • coeffCIter m₀ w₀ s 2 1 =
        ((detD m₀ w₀ ^ 4 * Ring.inverse (scaleScalar m₀ w₀ [true, true]) ^ 2) •
          coInv m₀ w₀) ^ 4 *
          (Ring.inverse (scaleScalar m₀ w₀ [true, true]) ^ 2 • coMat m₀ w₀ ^ 3) := by
      have h1 := hstep.1
      rw [hc1_1, hratio] at h1
      simpa [s] using h1
    rw [hmul, smul_pow, mul_pow, ← pow_mul, ← pow_mul, smul_mul_assoc, mul_smul_comm, smul_smul,
      hco43]
    rw [show detD m₀ w₀ ^ (4 * 4) * Ring.inverse (scaleScalar m₀ w₀ [true, true]) ^ (2 * 4) *
        Ring.inverse (scaleScalar m₀ w₀ [true, true]) ^ 2 =
        detD m₀ w₀ ^ 16 * Ring.inverse (scaleScalar m₀ w₀ [true, true]) ^ (2 + 8) by ring]
  have hc2_coef : coeffC m₀ w₀ s 2 * c₁Inv m₀ w₀ s ^ 2 =
      Ring.inverse (traceR m₀ w₀) • (1 : Matrix (Fin 2) (Fin 2) R) := by
    have htake1 : ([true, true] : List Bool).take 1 = [true] := rfl
    have htake2 : ([true, true] : List Bool).take 2 = [true, true] := rfl
    simp only [coeffC_def, c₁Inv_def, s, htake1, htake2, digitParity_singleton, expE_two_true,
      ↓reduceIte]
    simp only [show (2 : ℕ) - 1 = 1 by rfl, pow_one, show (2 : ℕ) ^ 2 - 1 - 2 = 1 by rfl,
      smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul]
    have hco_id : coInv m₀ w₀ ^ 2 * coMat m₀ w₀ ^ 2 = 1 := by
      rw [← Commute.mul_pow (coInv_mul_coMat_comm m₀ w₀) 2, coInv_mul_coMat m₀ w₀ hco_u, one_pow]
    rw [hco_id, ← mul_assoc, ← mul_pow, Ring.inverse_mul_cancel _ hd_u, one_pow, one_mul]
  have hc2_0 : Ring.inverse (bigL m₀ w₀ s 0) • coeffCIter m₀ w₀ s 0 2 =
      (detD m₀ w₀ ^ 2 * Ring.inverse (traceR m₀ w₀)) • coInv m₀ w₀ ^ 2 := by
    rw [hq_c 0 2 (by decide) (by decide), show (2 ^ (2 - 1) : ℕ) = 2 by decide, hc1_0, hc2_coef,
      smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul, mul_one]
  have hc2_1 : Ring.inverse (bigL m₀ w₀ s 1) • coeffCIter m₀ w₀ s 1 2 =
      ((detD m₀ w₀ ^ 8 * Ring.inverse (scaleScalar m₀ w₀ [true, true]) ^ 4) *
        Ring.inverse (traceR m₀ w₀)) • coInv m₀ w₀ ^ 2 := by
    rw [hq_c 1 2 (by decide) (by decide), show (2 ^ (2 - 1) : ℕ) = 2 by decide, hc1_1, hc2_coef,
      smul_pow, mul_pow, ← pow_mul, ← pow_mul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_one]
  have hc2_2 : Ring.inverse (bigL m₀ w₀ s 2) • coeffCIter m₀ w₀ s 2 2 =
      ((detD m₀ w₀ ^ 32 * Ring.inverse (scaleScalar m₀ w₀ [true, true]) ^ (4 + 16)) *
        Ring.inverse (traceR m₀ w₀)) • coInv m₀ w₀ ^ 2 := by
    rw [hq_c 2 2 (by decide) (by decide), show (2 ^ (2 - 1) : ℕ) = 2 by decide, hc1_2, hc2_coef,
      smul_pow, mul_pow, ← pow_mul, ← pow_mul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_one]
  have hrange3 : Finset.range 3 = ({0, 1, 2} : Finset ℕ) := by decide
  have hIcc2 : Finset.Icc 1 s.length = ({1, 2} : Finset ℕ) := by decide
  rw [hL3, hrange3, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, hIcc2]
  simp only [Finset.sum_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true,
    Finset.sum_singleton, hc1_0, hc1_1, hc1_2, hc2_0, hc2_1, hc2_2]
  congr 1
  rw [add_mul, add_mul]
  simp only [add_smul]
  abel

/-- Repaired $m_7$ expansion in Example 1 (`article3.tex` line 547): at $i = 3$ with
$s = [true, true]$, the third term in the first sum carries $d^{16}$ (rather than $d^4$),
yielding $m_7 = l^{1+4+16} \cdot (m_1 + (d + d^4/l^2 + d^{16}/l^{2+8}) co^{-1} +
(d^2 + d^8/l^4 + d^{32}/l^{4+16}) r^{-1} co^{-2})$. -/
theorem example1_m7_eq {A : Type*} [Finite A] (a b : A) :
    let m₀ := wordInvMat [a]
    let w₀ := wordInvMat [b]
    let d := detD m₀ w₀
    let r := traceR m₀ w₀
    let coi := coInv m₀ w₀
    let l := scaleScalar m₀ w₀ [true, true]
    let linv := Ring.inverse l
    matM m₀ w₀ [true, true, true, true, true, true] =
      l ^ (1 + 4 + 16) •
        (matM₁ m₀ w₀ +
          (d + d ^ 4 * linv ^ 2 + d ^ 16 * linv ^ (2 + 8)) • coi +
          ((d ^ 2 + d ^ 8 * linv ^ 4 + d ^ 32 * linv ^ (4 + 16)) * Ring.inverse r) •
            coi ^ 2) := by
  dsimp only
  set m₀ := wordInvMat [a]
  set w₀ := wordInvMat [b]
  have hm1_eq : matM₁ m₀ w₀ = wordInvMat ([a] ++ [b]) := by rw [matM₁_def, wordInvMat_append]
  have hd_u : IsUnit (detD m₀ w₀) := by
    rw [detD_def, hm1_eq, det_wordInvMat]
    simp [(isUnit_invVar a).pow 2, (isUnit_invVar b).pow 2]
  obtain ⟨_, _, hr_u, _, _, hco_u⟩ :=
    wordInvMat_traceR_coMat_units (u := [a]) (v := [b]) (by simp) (by simp)
  rw [matM_two_true_rep3_eq m₀ w₀ hd_u hr_u hco_u]

/-- Counterexample to the printed `d^4 / l^{2+8}` misprint in $m_7$ (`article3.tex` line 547):
for $A = \mathrm{Fin}\, 2$, $a = 0$, $b = 1$, replacing $d^{16}$ by $d^4$ disagrees with
`matM m₀ w₀ [true, true, true, true, true, true]`. -/
theorem example1_m7_typo_counterexample :
    let m₀ := wordInvMat [(0 : Fin 2)]
    let w₀ := wordInvMat [(1 : Fin 2)]
    let d := detD m₀ w₀
    let r := traceR m₀ w₀
    let coi := coInv m₀ w₀
    let l := scaleScalar m₀ w₀ [true, true]
    let linv := Ring.inverse l
    matM m₀ w₀ [true, true, true, true, true, true] ≠
      l ^ (1 + 4 + 16) •
        (matM₁ m₀ w₀ +
          (d + d ^ 4 * linv ^ 2 + d ^ 4 * linv ^ (2 + 8)) • coi +
          ((d ^ 2 + d ^ 8 * linv ^ 4 + d ^ 32 * linv ^ (4 + 16)) * Ring.inverse r) •
            coi ^ 2) := by
  dsimp only
  intro heq
  rw [example1_m7_eq (0 : Fin 2) 1] at heq
  set m₀ := wordInvMat [(0 : Fin 2)]
  set w₀ := wordInvMat [(1 : Fin 2)]
  set d := detD m₀ w₀
  set r := traceR m₀ w₀
  set l := scaleScalar m₀ w₀ [true, true]
  set linv := Ring.inverse l
  set coi := coInv m₀ w₀
  have hm1_eq : matM₁ m₀ w₀ = wordInvMat ([(0 : Fin 2)] ++ [(1 : Fin 2)]) := by
    rw [matM₁_def, wordInvMat_append]
  obtain ⟨hr_mem, hr_val, hr_u, hco_det_mem, hco_det_val, hco_u⟩ :=
    wordInvMat_traceR_coMat_units (u := [(0 : Fin 2)]) (v := [(1 : Fin 2)]) (by simp) (by simp)
  have hl_u : IsUnit l := isUnit_scaleScalar m₀ w₀ hr_u hco_u [true, true]
  have heq1 := congrArg (fun M ↦ Ring.inverse (l ^ (1 + 4 + 16)) • M) heq
  rw [smul_smul, Ring.inverse_mul_cancel _ (hl_u.pow _), one_smul, smul_smul,
    Ring.inverse_mul_cancel _ (hl_u.pow _), one_smul] at heq1
  have hco_cancel : ∀ x : (ZMod 2)⟦Fin 2 →₀ ℤ⟧,
      (x • coi) * coMat m₀ w₀ = x • (1 : Matrix (Fin 2) (Fin 2) ((ZMod 2)⟦Fin 2 →₀ ℤ⟧)) :=
    fun x ↦ by rw [smul_mul_assoc, coInv_mul_coMat m₀ w₀ hco_u]
  have heq_coi :
      (d + d ^ 4 * linv ^ 2 + d ^ 16 * linv ^ (2 + 8)) • coi =
        (d + d ^ 4 * linv ^ 2 + d ^ 4 * linv ^ (2 + 8)) • coi :=
    add_left_cancel (add_right_cancel heq1)
  have heq3 := congrArg (fun M ↦ (M * coMat m₀ w₀) 0 0) heq_coi
  rw [hco_cancel, hco_cancel, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one] at heq3
  have heq4 : d ^ 16 * linv ^ (2 + 8) = d ^ 4 * linv ^ (2 + 8) := add_left_cancel heq3
  have hv := congrArg seriesVal heq4
  have hd_val : seriesVal d = 4 := by
    rw [show d = detD m₀ w₀ from rfl, detD_def, hm1_eq, seriesVal_det_wordInvMat]; rfl
  have hl_val : seriesVal linv = 0 := by
    have hl_mem : l ∈ Set.range (ofMvPowerSeries (A := Fin 2)) := by
      rw [show l = scaleScalar m₀ w₀ [true, true] from rfl, scaleScalar_def, expE_two_true]
      rcases hr_mem with ⟨pr, hpr⟩; rcases hco_det_mem with ⟨pc, hpc⟩
      exact ⟨pr ^ 1 * pc ^ 1, by simp only [map_mul, map_pow, hpr, hpc]; rfl⟩
    have hl_val0 : seriesVal l = 0 := by
      rw [show l = scaleScalar m₀ w₀ [true, true] from rfl, scaleScalar_def, expE_two_true,
        seriesVal_mul, seriesVal_pow, seriesVal_pow, hr_val, hco_det_val, smul_zero, smul_zero,
        add_zero]
    exact (isUnit_and_seriesVal_of_mem_range_ofMvPowerSeries hl_mem hl_val0).2.2.1
  rw [seriesVal_mul, seriesVal_mul, seriesVal_pow, seriesVal_pow, seriesVal_pow,
    hd_val, hl_val, smul_zero, add_zero, add_zero] at hv
  exact absurd (WithTop.coe_inj.mp hv) (by decide)

/-- Remark 1.2 (`article3.tex` line 291): first $16$ terms of $\sigma^{-1}(\mathbf{p})$. -/
theorem diffSeq_huPeriodDoubling_prefix :
    (List.range 16).map (diffSeq huPeriodDoubling) =
      [1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0] := by
  have h0 : TauCeti.periodDoubling 0 = false := TauCeti.periodDoubling_zero
  have h1 : TauCeti.periodDoubling 1 = true := TauCeti.periodDoubling_one
  have h2 : TauCeti.periodDoubling 2 = false := TauCeti.periodDoubling_two_mul 1
  have h3 : TauCeti.periodDoubling 3 = false := by
    simpa [h1] using TauCeti.periodDoubling_two_mul_add_one 1
  have h4 : TauCeti.periodDoubling 4 = false := TauCeti.periodDoubling_two_mul 2
  have h5 : TauCeti.periodDoubling 5 = true := by
    simpa [h2] using TauCeti.periodDoubling_two_mul_add_one 2
  have h6 : TauCeti.periodDoubling 6 = false := TauCeti.periodDoubling_two_mul 3
  have h7 : TauCeti.periodDoubling 7 = true := by
    simpa [h3] using TauCeti.periodDoubling_two_mul_add_one 3
  rw [show List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] by decide]
  simp only [List.map_cons, List.map_nil, diffSeq_huPeriodDoubling,
    huPeriodDoubling_eq_ite_periodDoubling]
  simp [h0, h1, h2, h3, h4, h5, h6, h7]

end ThueMorseAndExample1

section Example2

/-- Control sequence $\Upsilon_2 = (011)^\infty$ for Section 3.1 Example 2. -/
def ex2Control (n : ℕ) : Bool := decide (n % 3 ≠ 0)

lemma ex2Control_def (n : ℕ) : ex2Control n = decide (n % 3 ≠ 0) := by rfl

theorem ex2Control_periodic : Function.Periodic ex2Control 3 := fun n ↦ by
  simp [ex2Control_def, Nat.add_mod_right]

theorem even_card_ex2Control :
    Even ((Finset.range 3).filter (fun i ↦ ex2Control i)).card := by decide

/-- Step-1 reduction of `wordGPair [a] [b] ex2Control` matches the initial matrices
$m_0 = S(1/a)^2$ and $w_0 = S(1/b)^2$ of `article3.tex` lines 569–570, and shifts the control
word to `s = [true, false, true]` (Example 2 Eq. `\label{eq:eg2key}`). -/
theorem example2_step_one {A : Type*} (a b : A) :
    wordGU [a] [b] ex2Control 1 = [a, a] ∧
      wordGV [a] [b] ex2Control 1 = [b, b] ∧
      wordInvMat [a, a] = wordInvMat [a] ^ 2 ∧
      wordInvMat [b, b] = wordInvMat [b] ^ 2 ∧
      (List.range 3).map (fun j ↦ ex2Control (1 + (j + 1))) = [true, false, true] := by
  refine ⟨?_, ?_, ?_, ?_, by decide⟩
  · rw [wordGU_succ, wordGU_zero]; simp [ex2Control_def]
  · rw [wordGV_succ, wordGV_zero]; simp [ex2Control_def]
  · rw [show ([a, a] : List A) = [a] ++ [a] from rfl, wordInvMat_append, sq]
  · rw [show ([b, b] : List A) = [b] ++ [b] from rfl, wordInvMat_append, sq]

/-- Section 3.1 Example 2 (`article3.tex` lines 565–613): for any letters `a, b : A` over a
finite alphabet `A`, $\mathrm{CF}(\mathcal{G}([a], [b], (011)^\infty))$ is algebraic over
$\mathbb{F}_2(A)$ of degree at most $8$. -/
theorem isAlgebraic_cf_example2 {A : Type*} [Finite A] (a b : A) :
    IsAlgebraic (FractionRing (MvPolynomial A (ZMod 2)))
        (toSeriesFrac (cf (seqG [a] [b] ex2Control (by simp) (by simp)))) ∧
      (minpoly (FractionRing (MvPolynomial A (ZMod 2)))
        (toSeriesFrac (cf (seqG [a] [b] ex2Control (by simp) (by simp))))).natDegree ≤ 8 := by
  simpa only [show (2 : ℕ) ^ 3 = 8 by norm_num] using
    isAlgebraic_cf_seqG (by simp) (by simp) (k := 3) (by decide) ex2Control_periodic
      even_card_ex2Control

/-- Non-vacuity benchmark for Example 2 on $A = \mathrm{Fin}\, 2$ with $a = 0$ and $b = 1$. -/
theorem isAlgebraic_cf_example2_fin2 :
    IsAlgebraic (FractionRing (MvPolynomial (Fin 2) (ZMod 2)))
        (toSeriesFrac (cf (seqG [(0 : Fin 2)] [1] ex2Control (by simp) (by simp)))) ∧
      (minpoly (FractionRing (MvPolynomial (Fin 2) (ZMod 2)))
        (toSeriesFrac (cf (seqG [(0 : Fin 2)] [1] ex2Control (by simp) (by simp))))).natDegree
          ≤ 8 :=
  isAlgebraic_cf_example2 (0 : Fin 2) 1

/-- Example 2 key matrix identity (`\label{eq:eg2key}`, `article3.tex` line 582) for
$m_0 = S(1/a)^2$ and $w_0 = S(1/b)^2$. -/
theorem example2_m4_eq {A : Type*} [Finite A] (a b : A) :
    let m₀ := wordInvMat [a, a]
    let w₀ := wordInvMat [b, b]
    let d := detD m₀ w₀
    let r := traceR m₀ w₀
    let coi := coInv m₀ w₀
    let l := scaleScalar m₀ w₀ [true, false, true]
    matM m₀ w₀ [true, false, true] =
      (matM₁ m₀ w₀ + d • coi + d ^ 2 • coi ^ 3 +
          (d ^ 4 * Ring.inverse r) • coi ^ 6) * (l • 1) := by
  dsimp only
  set m₀ := wordInvMat [a, a]
  set w₀ := wordInvMat [b, b]
  obtain ⟨_, _, hr_u, _, _, hco_u⟩ :=
    wordInvMat_traceR_coMat_units (u := [a, a]) (v := [b, b]) (by simp) (by simp)
  have hl : scaleScalar m₀ w₀ [true, false, true] •
      (1 : Matrix (Fin 2) (Fin 2) ((ZMod 2)⟦A →₀ ℤ⟧)) =
      traceR m₀ w₀ • coMat m₀ w₀ ^ 6 := by
    rw [← scaleFactor_eq_scaleScalar_smul m₀ w₀ digitParity_true_false_true,
      scaleFactor_def, expE_true_false_true]
    simp
  rw [hl]
  exact matM_true_false_true_eq hr_u hco_u

end Example2

section Section2Errata

/-- Standing-assumption counterexample to the Section 2 Lemma 2.3 proof claim
$\mathrm{val}(d_j) \ge 2^{2j}$ (`article3.tex` line 437): for the period-doubling parameters
$W_0 = []$ and $\varepsilon(k) = (k \bmod 2 == 0 ? 1 : 0)$ over $\mathbb{F}_2$, every $j$ has
$\mathrm{val}(d_j) = 2^{j+1} - 2 < 2^{2j}$. -/
theorem pdSeriesD_val_lt_two_pow_two_mul_counterexample :
    let W₀ : List (ZMod 2) := []
    let ε : ℕ → ZMod 2 := fun k ↦ if k % 2 = 0 then 1 else 0
    0 < 2 ∧ Function.Periodic ε 2 ∧
      (∀ j : ℕ, seriesVal (pdSeriesD W₀ ε j) < ((2 ^ (2 * j) : ℤ) : WithTop ℤ)) ∧
      seriesVal (pdSeriesD W₀ ε 0) = 0 ∧
      seriesVal (pdSeriesD W₀ ε 1) = 2 ∧
      seriesVal (pdSeriesD W₀ ε 2) = 6 := by
  refine ⟨by decide, fun k ↦ by dsimp only; rw [Nat.add_mod_right], fun j ↦ ?_, ?_, ?_, ?_⟩
  · rw [(pdSeriesD_props [] _ j).2.2, length_wordP, WithTop.coe_lt_coe]
    have hlt : 2 * (2 ^ j * (([] : List (ZMod 2)).length + 1) - 1) < 2 ^ (2 * j) := by
      simp only [List.length_nil, zero_add, mul_one]
      cases j with
      | zero => decide
      | succ k =>
        have h1 : 2 ^ (k + 2) ≤ 2 ^ (2 * (k + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
        have h2 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
        rw [pow_succ' 2 (k + 1)] at h1
        omega
    exact_mod_cast hlt
  · rw [(pdSeriesD_props [] _ 0).2.2, length_wordP]; rfl
  · rw [(pdSeriesD_props [] _ 1).2.2, length_wordP]; rfl
  · rw [(pdSeriesD_props [] _ 2).2.2, length_wordP]; rfl

private lemma pd2_errata_periodic :
    Function.Periodic (fun k : ℕ ↦ if k % 2 = 0 then (0 : Fin 2) else 1) 2 :=
  fun k ↦ by dsimp only; rw [Nat.add_mod_right]

private lemma pd2_errata_H0_ne_zero :
    pdSeriesH ([0, 1] : List (Fin 2)) (fun k ↦ if k % 2 = 0 then 0 else 1) 2 0 ≠ 0 := by
  let W₀ : List (Fin 2) := [0, 1]
  let ε : ℕ → Fin 2 := fun k ↦ if k % 2 = 0 then 0 else 1
  let H0 : (ZMod 2)⟦Fin 2 →₀ ℤ⟧ := pdSeriesH W₀ ε 2 0
  have hsum0 : Summable fun k ↦ pdSeriesTerm W₀ ε (k * 2) := by
    simpa only [Nat.add_zero] using (summable_pdSeriesTerm_mul_period W₀ ε (by decide : 0 < 2) 0).1
  have htail_sum : Summable fun k ↦ pdSeriesTerm W₀ ε ((k + 1) * 2) := by
    have h1 := (summable_nat_add_iff 1).mpr hsum0
    simpa only [Nat.add_mul, one_mul, Nat.add_comm 2] using h1
  have hH0_eq : H0 = ∑' k, pdSeriesTerm W₀ ε (k * 2) := by
    simpa only [H0, Nat.add_zero] using pdSeriesH_def W₀ ε 2 0
  have htail_eq : H0 - pdSeriesTerm W₀ ε 0 = ∑' k, pdSeriesTerm W₀ ε ((k + 1) * 2) := by
    have hsplit := hsum0.tsum_eq_zero_add
    rw [Nat.zero_mul, ← hH0_eq] at hsplit
    rw [hsplit]; ring
  have htail_val : (22 : WithTop ℤ) ≤ seriesVal (H0 - pdSeriesTerm W₀ ε 0) := by
    rw [htail_eq]
    have hterm_val : ∀ k : ℕ, (22 : WithTop ℤ) ≤ seriesVal (pdSeriesTerm W₀ ε ((k + 1) * 2)) := by
      intro k
      rw [pdSeriesTerm_def, seriesVal_mul,
        (pdSeriesBigL_props W₀ ε ((k + 1) * 2 + 1)).2.2.2.2.1, add_zero,
        (pdSeriesD_props W₀ ε ((k + 1) * 2)).2.2, length_wordP]
      have h4 : 4 ≤ 2 ^ ((k + 1) * 2) :=
        show (2 : ℕ) ^ 2 ≤ 2 ^ ((k + 1) * 2) from Nat.pow_le_pow_right (by decide) (by omega)
      have hlen : W₀.length = 2 := rfl
      rw [hlen]
      have hle : 22 ≤ 2 * (2 ^ ((k + 1) * 2) * (2 + 1) - 1) := by omega
      have hleZ : (22 : ℤ) ≤ 2 * ((2 ^ ((k + 1) * 2) * (2 + 1) - 1 : ℕ) : ℤ) := by
        exact_mod_cast hle
      have h22 : (22 : WithTop ℤ) = ((22 : ℤ) : WithTop ℤ) := rfl
      rw [h22, WithTop.coe_le_coe]
      exact hleZ
    have hball : ∀ N : ℕ,
        ∑ k ∈ Finset.range N, pdSeriesTerm W₀ ε ((k + 1) * 2) ∈
          Metric.closedBall (0 : (ZMod 2)⟦Fin 2 →₀ ℤ⟧) ((2 : ℝ) ^ (-(22 : ℤ))) := by
      intro N
      rw [Metric.mem_closedBall, dist_mvLaurent_def, sub_zero, seriesNorm_le_zpow_iff]
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ]
        exact le_trans (le_min ih (hterm_val N)) (min_seriesVal_le_seriesVal_add _ _)
    have hlim_ball :
        ∑' k, pdSeriesTerm W₀ ε ((k + 1) * 2) ∈
          Metric.closedBall (0 : (ZMod 2)⟦Fin 2 →₀ ℤ⟧) ((2 : ℝ) ^ (-(22 : ℤ))) :=
      Metric.isClosed_closedBall.mem_of_tendsto htail_sum.hasSum.tendsto_sum_nat
        (Filter.Eventually.of_forall hball)
    rwa [Metric.mem_closedBall, dist_mvLaurent_def, sub_zero, seriesNorm_le_zpow_iff] at hlim_ball
  have hterm0_val : seriesVal (pdSeriesTerm W₀ ε 0) = 4 := by
    rw [pdSeriesTerm_def, seriesVal_mul, (pdSeriesBigL_props W₀ ε 1).2.2.2.2.1, add_zero,
      (pdSeriesD_props W₀ ε 0).2.2, length_wordP]; rfl
  have hH0_val : seriesVal H0 = 4 := by
    have hlt : seriesVal (pdSeriesTerm W₀ ε 0) < seriesVal (H0 - pdSeriesTerm W₀ ε 0) := by
      rw [hterm0_val]; exact lt_of_lt_of_le (by decide : (4 : WithTop ℤ) < 22) htail_val
    have hdecomp : H0 = pdSeriesTerm W₀ ε 0 + (H0 - pdSeriesTerm W₀ ε 0) := by ring
    conv_lhs => rw [hdecomp]
    rw [seriesVal_add_eq_min_of_ne (ne_of_lt hlt), min_eq_left hlt.le, hterm0_val]
  exact seriesVal_ne_top_iff.mp (hH0_val ▸ WithTop.coe_ne_top)

private lemma pd2_errata_bigL_two :
    let W₀ : List (Fin 2) := [0, 1]
    let ε : ℕ → Fin 2 := fun k ↦ if k % 2 = 0 then 0 else 1
    pdSeriesBigL W₀ ε 2 = pdSeriesBigL W₀ ε 1 ^ 2 * (1 + invVar (1 : Fin 2) ^ 2) := by
  dsimp only
  let W₀ : List (Fin 2) := [0, 1]
  let ε : ℕ → Fin 2 := fun k ↦ if k % 2 = 0 then 0 else 1
  let x₀ : (ZMod 2)⟦Fin 2 →₀ ℤ⟧ := invVar (0 : Fin 2)
  let x₁ : (ZMod 2)⟦Fin 2 →₀ ℤ⟧ := invVar (1 : Fin 2)
  let L1 : (ZMod 2)⟦Fin 2 →₀ ℤ⟧ := pdSeriesBigL W₀ ε 1
  have hm0_00 : wordInvMat W₀ 0 0 = 1 + x₁ * x₀ := by
    simp [W₀, wordInvMat_cons, Matrix.mul_apply, Fin.sum_univ_two, x₀, x₁]
  have hm0_01 : wordInvMat W₀ 0 1 = x₀ := by
    simp [W₀, wordInvMat_cons, Matrix.mul_apply, Fin.sum_univ_two, x₀]
  have hm0_10 : wordInvMat W₀ 1 0 = x₁ := by
    simp [W₀, wordInvMat_cons, Matrix.mul_apply, Fin.sum_univ_two, x₁]
  have hL1_sm : L1 = pdSeriesSmallL W₀ ε 0 := by
    dsimp only [L1]
    rw [pdSeriesBigL_succ, pdSeriesBigL_zero, one_mul]
  have hm1_eq : pdSeriesMat W₀ ε 1 =
      L1 • wordInvMat W₀ + pdSeriesD W₀ ε 0 • pdSeriesB ε 0 := by
    rw [pdSeriesMat_one, hL1_sm]
  have hl1_eq : pdSeriesSmallL W₀ ε 1 = L1 * (1 + x₁ ^ 2) := by
    have hε1 : ε 1 = 1 := rfl
    rw [pdSeriesSmallL_def, hε1, hm1_eq]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pdSeriesB_01, pdSeriesB_10,
      pdSeriesB_00, mul_zero, add_zero, hm0_01, hm0_10, hm0_00]
    have hsym : (L1 * x₀ + pdSeriesD W₀ ε 0 * invVar (ε 0)) +
        (L1 * x₁ + pdSeriesD W₀ ε 0 * invVar (ε 0)) = L1 * (x₀ + x₁) := by
      calc L1 * x₀ + pdSeriesD W₀ ε 0 * invVar (ε 0) +
              (L1 * x₁ + pdSeriesD W₀ ε 0 * invVar (ε 0))
          = (L1 * x₀ + L1 * x₁) +
              (pdSeriesD W₀ ε 0 * invVar (ε 0) + pdSeriesD W₀ ε 0 * invVar (ε 0)) := by ring
        _ = L1 * (x₀ + x₁) := by rw [CharTwo.add_self_eq_zero, add_zero, mul_add]
    have hx1 : invVar (1 : Fin 2) = x₁ := rfl
    rw [hsym, hx1]
    calc L1 * (x₀ + x₁) * x₁ + L1 * (1 + x₁ * x₀)
        = L1 * (1 + x₁ ^ 2) + L1 * (x₀ * x₁ + x₀ * x₁) := by ring
      _ = L1 * (1 + x₁ ^ 2) := by rw [CharTwo.add_self_eq_zero, mul_zero, add_zero]
  change pdSeriesBigL W₀ ε 2 = L1 ^ 2 * (1 + x₁ ^ 2)
  rw [pdSeriesBigL_succ, hl1_eq]; ring

private lemma pd2_errata_absurd_of_mul_one_add {u : (ZMod 2)⟦Fin 2 →₀ ℤ⟧} (hu : IsUnit u)
    (h : u * (1 + invVar (1 : Fin 2) ^ 4) = u) : False := by
  let x₁ : (ZMod 2)⟦Fin 2 →₀ ℤ⟧ := invVar (1 : Fin 2)
  have h1x : 1 + x₁ ^ 4 = 1 := mul_left_cancel₀ hu.ne_zero (h.trans (mul_one u).symm)
  have hx0 : x₁ ^ 4 = 0 := by
    have hadd := congrArg (· + 1) h1x
    have h2 : (1 : (ZMod 2)⟦Fin 2 →₀ ℤ⟧) + 1 = 0 := CharTwo.add_self_eq_zero 1
    calc x₁ ^ 4 = x₁ ^ 4 + (1 + 1) := by rw [h2, add_zero]
      _ = (1 + x₁ ^ 4) + 1 := by ring
      _ = 1 + 1 := hadd
      _ = 0 := h2
  exact ((isUnit_invVar (1 : Fin 2)).pow 4).ne_zero hx0

/-- Standing-assumption counterexample to Eq. `\label{eq:pd2H}` (`article3.tex` lines 465–469),
$H_0^{2^n} \cdot \lambda / L_1 = H_0 + d_0 / L_1$: for $A = \mathrm{Fin}\, 2$, non-palindromic
initial word $W_0 = [0, 1]$, and period-$2$ sequence
$\varepsilon(k) = (k \bmod 2 : \mathrm{Fin}\, 2)$, all Section 2 and Theorem 1.1 hypotheses hold,
yet $L_3 = L_1^5 (1 + a_1^{-4}) \ne L_1^5$ and `\label{eq:pd2H}` fails. -/
theorem pd2H_counterexample :
    let W₀ : List (Fin 2) := [0, 1]
    let ε : ℕ → Fin 2 := fun k ↦ if k % 2 = 0 then 0 else 1
    0 < 2 ∧ Function.Periodic ε 2 ∧
      pdSeriesH W₀ ε 2 0 ^ (2 ^ 2) *
          (pdSeriesLambda ε 2 * Ring.inverse (pdSeriesBigL W₀ ε 1)) ≠
        pdSeriesH W₀ ε 2 0 + pdSeriesTerm W₀ ε 0 := by
  let W₀ : List (Fin 2) := [0, 1]
  let ε : ℕ → Fin 2 := fun k ↦ if k % 2 = 0 then 0 else 1
  have hper : Function.Periodic ε 2 := pd2_errata_periodic
  refine ⟨by decide, hper, fun hbad ↦ ?_⟩
  let x₁ : (ZMod 2)⟦Fin 2 →₀ ℤ⟧ := invVar (1 : Fin 2)
  let H0 : (ZMod 2)⟦Fin 2 →₀ ℤ⟧ := pdSeriesH W₀ ε 2 0
  let lam : (ZMod 2)⟦Fin 2 →₀ ℤ⟧ := pdSeriesLambda ε 2
  let L1 : (ZMod 2)⟦Fin 2 →₀ ℤ⟧ := pdSeriesBigL W₀ ε 1
  let L2 : (ZMod 2)⟦Fin 2 →₀ ℤ⟧ := pdSeriesBigL W₀ ε 2
  let L3 : (ZMod 2)⟦Fin 2 →₀ ℤ⟧ := pdSeriesBigL W₀ ε 3
  have hfrob : H0 ^ (2 ^ 2) * (lam * L1 ^ (2 ^ 2) * Ring.inverse L3) =
      H0 + pdSeriesTerm W₀ ε 0 := by
    have h0 := pdSeriesH_zero_frobenius_eq W₀ (by decide : 0 < 2) hper
    rw [add_assoc] at h0
    exact CharTwo.add_eq_zero.mp h0
  have heq_coef : H0 ^ 4 * (lam * Ring.inverse L1) =
      H0 ^ 4 * (lam * L1 ^ 4 * Ring.inverse L3) := hbad.trans hfrob.symm
  have hH0_ne : H0 ≠ 0 := pd2_errata_H0_ne_zero
  have hlam_u : IsUnit lam := by
    rw [show lam = pdSeriesLambda ε 2 from rfl, pdSeriesLambda_def]
    exact IsUnit.prod_iff.mpr fun i _ ↦ (isUnit_invVar _).pow _
  have hcoef_ne : H0 ^ 4 * lam ≠ 0 := mul_ne_zero (pow_ne_zero 4 hH0_ne) hlam_u.ne_zero
  have hinv_eq : Ring.inverse L1 = L1 ^ 4 * Ring.inverse L3 := by
    apply mul_left_cancel₀ hcoef_ne
    calc (H0 ^ 4 * lam) * Ring.inverse L1 = H0 ^ 4 * (lam * Ring.inverse L1) := by ring
      _ = H0 ^ 4 * (lam * L1 ^ 4 * Ring.inverse L3) := heq_coef
      _ = (H0 ^ 4 * lam) * (L1 ^ 4 * Ring.inverse L3) := by ring
  have hL1_u : IsUnit L1 := (pdSeriesBigL_props W₀ ε 1).2.2.1
  have hL3_u : IsUnit L3 := (pdSeriesBigL_props W₀ ε 3).2.2.1
  have hL3_pow5 : L3 = L1 ^ 5 := by
    calc L3 = (Ring.inverse L1 * L1) * L3 := by rw [Ring.inverse_mul_cancel _ hL1_u, one_mul]
      _ = (L1 ^ 4 * Ring.inverse L3 * L1) * L3 := by rw [hinv_eq]
      _ = (L1 ^ 4 * L1) * (Ring.inverse L3 * L3) := by ring
      _ = L1 ^ 5 := by rw [Ring.inverse_mul_cancel _ hL3_u, mul_one, ← pow_succ]
  have hL3_eq : L3 = L1 ^ 5 * (1 + x₁ ^ 4) := by
    have hL3' : L3 = L2 ^ 2 * L1 := by
      simpa only [L3, L2, L1, Nat.pow_one] using pdSeriesBigL_add_period W₀ hper 1
    dsimp only [L2, L1] at hL3' ⊢
    rw [hL3', pd2_errata_bigL_two, mul_pow, ← pow_mul]
    have hsq : (1 + x₁ ^ 2) ^ 2 = 1 + x₁ ^ 4 := by
      rw [CharTwo.add_sq, one_pow, ← pow_mul]
    rw [hsq]; ring
  exact pd2_errata_absurd_of_mul_one_add (hL1_u.pow 5) (hL3_eq.symm.trans hL3_pow5)

/-- Standing-assumption counterexample to Eq. `\label{eq:pd2Hj}` (`article3.tex` lines 480–482),
$H_j = H_0^{2^j} \cdot (d_j / d_0^{2^j}) \cdot (L_{j+1} / L_1^{2^j})$: for $A = \mathrm{Fin}\, 2$,
non-palindromic word $W_0 = [0, 1]$, period-$2$ sequence
$\varepsilon(k) = (k \bmod 2 : \mathrm{Fin}\, 2)$, and $j = 1$ ($1 \le j < n = 2$), all Section 2
and Theorem 1.1 hypotheses hold, yet $L_2^2 = L_1^4 (1 + a_1^{-4}) \ne L_1^4$ and
`\label{eq:pd2Hj}` fails. -/
theorem pd2Hj_counterexample :
    let W₀ : List (Fin 2) := [0, 1]
    let ε : ℕ → Fin 2 := fun k ↦ if k % 2 = 0 then 0 else 1
    0 < 2 ∧ Function.Periodic ε 2 ∧ 1 ≤ 1 ∧ 1 < 2 ∧
      pdSeriesH W₀ ε 2 1 ≠
        pdSeriesH W₀ ε 2 0 ^ (2 ^ 1) *
            (pdSeriesD W₀ ε 1 * Ring.inverse (pdSeriesD W₀ ε 0) ^ (2 ^ 1)) *
          (pdSeriesBigL W₀ ε (1 + 1) * Ring.inverse (pdSeriesBigL W₀ ε 1) ^ (2 ^ 1)) := by
  let W₀ : List (Fin 2) := [0, 1]
  let ε : ℕ → Fin 2 := fun k ↦ if k % 2 = 0 then 0 else 1
  have hper : Function.Periodic ε 2 := pd2_errata_periodic
  refine ⟨by decide, hper, le_rfl, by decide, fun hbad ↦ ?_⟩
  let x₁ : (ZMod 2)⟦Fin 2 →₀ ℤ⟧ := invVar (1 : Fin 2)
  let H0 : (ZMod 2)⟦Fin 2 →₀ ℤ⟧ := pdSeriesH W₀ ε 2 0
  let d0 : (ZMod 2)⟦Fin 2 →₀ ℤ⟧ := pdSeriesD W₀ ε 0
  let d1 : (ZMod 2)⟦Fin 2 →₀ ℤ⟧ := pdSeriesD W₀ ε 1
  let L1 : (ZMod 2)⟦Fin 2 →₀ ℤ⟧ := pdSeriesBigL W₀ ε 1
  let L2 : (ZMod 2)⟦Fin 2 →₀ ℤ⟧ := pdSeriesBigL W₀ ε 2
  have htrue := pdSeriesH_eq_pow_mul W₀ (by decide : 0 < 2) hper 1
  have heq : H0 ^ 2 * d1 * Ring.inverse d0 ^ 2 * (L2 * Ring.inverse L1 ^ 2) =
      H0 ^ 2 * d1 * Ring.inverse d0 ^ 2 * (L1 ^ 2 * Ring.inverse L2) := by
    calc H0 ^ 2 * d1 * Ring.inverse d0 ^ 2 * (L2 * Ring.inverse L1 ^ 2)
        = pdSeriesH W₀ ε 2 1 := by rw [hbad]; ring
      _ = H0 ^ 2 * d1 * Ring.inverse d0 ^ 2 * (L1 ^ 2 * Ring.inverse L2) := by rw [htrue]; ring
  have hd0_inv_u : IsUnit (Ring.inverse d0) := by
    rcases (pdSeriesD_props W₀ ε 0).2.1 with ⟨u, hu⟩
    dsimp only [d0]; rw [← hu, Ring.inverse_unit]; exact u⁻¹.isUnit
  have hcoef_ne : H0 ^ 2 * d1 * Ring.inverse d0 ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 pd2_errata_H0_ne_zero)
      (pdSeriesD_props W₀ ε 1).2.1.ne_zero) (hd0_inv_u.pow 2).ne_zero
  have hratio : L2 * Ring.inverse L1 ^ 2 = L1 ^ 2 * Ring.inverse L2 :=
    mul_left_cancel₀ hcoef_ne heq
  have hL1_u : IsUnit L1 := (pdSeriesBigL_props W₀ ε 1).2.2.1
  have hL2_u : IsUnit L2 := (pdSeriesBigL_props W₀ ε 2).2.2.1
  have hL2_sq : L2 ^ 2 = L1 ^ 4 := by
    calc L2 ^ 2 = L2 * (Ring.inverse L1 * L1) ^ 2 * L2 := by
          rw [Ring.inverse_mul_cancel _ hL1_u, one_pow, mul_one, sq]
      _ = (L2 * Ring.inverse L1 ^ 2) * (L1 ^ 2 * L2) := by ring
      _ = (L1 ^ 2 * Ring.inverse L2) * (L1 ^ 2 * L2) := by rw [hratio]
      _ = L1 ^ 4 * (Ring.inverse L2 * L2) := by ring
      _ = L1 ^ 4 := by rw [Ring.inverse_mul_cancel _ hL2_u, mul_one]
  have hL2_sq_exact : L2 ^ 2 = L1 ^ 4 * (1 + x₁ ^ 4) := by
    have hsq : (1 + x₁ ^ 2) ^ 2 = 1 + x₁ ^ 4 := by
      rw [CharTwo.add_sq, one_pow, ← pow_mul]
    dsimp only [L2, L1]
    rw [pd2_errata_bigL_two, mul_pow, ← pow_mul, hsq]
  exact pd2_errata_absurd_of_mul_one_add (hL1_u.pow 4) (hL2_sq_exact.symm.trans hL2_sq)

end Section2Errata

end Papers.arxiv_2301_09958
