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

public import PaperLib.RingTheory.LaurentSeries.ContinuedFraction
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.HahnSeries.Summable
public import Mathlib.RingTheory.LaurentSeries
public import Papers.arxiv_2301_09958.MvLaurentSeries

/-!
# Continued Fractions and Polynomial Specialization over $\mathbb{F}_2((A))$

This module builds on `Papers.«arxiv-2301.09958».MvLaurentSeries` to formalize finite and infinite
continued fractions $\mathrm{CF}(\mathbf{u}) = [u_0, u_1, \dots] \in \mathbb{F}_2((A))$, their
convergent matrices $M_n$ and reciprocal ratio formulas, and specialization to univariate Laurent
series $\mathbb{F}_2((1/z))$, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2301.09958».cfFinite`, `Papers.«arxiv-2301.09958».cfConv`,
  `Papers.«arxiv-2301.09958».cfInvStepMat`, `Papers.«arxiv-2301.09958».wordInvMat`,
  `Papers.«arxiv-2301.09958».cfMat`, `Papers.«arxiv-2301.09958».cf`: finite and infinite
  continued fractions in $\mathbb{F}_2((A))$, matrix convergent formulas `cfConv_eq_cfMat_div` and
  `ringInverse_cfConv_eq_cfMat_div`, exact convergent error valuation
  `seriesVal_cfConv_succ_sub_cfConv`, limit shift equation `cf_eq_formalVar_add_inv_shift`, and
  subsequence matrix-quotient convergence `toSeriesFrac_cf_eq_div_of_tendsto_cfMat`.
- `Papers.«arxiv-2301.09958».specializeAtInf`,
  `Papers.«arxiv-2301.09958».tendsto_infAbs_specializeAtInf_of_bddBelow`,
  `Papers.«arxiv-2301.09958».continuous_specializeAtInf_of_natDegree_eq`,
  `Papers.«arxiv-2301.09958».specializeAtInf_cf`: specialization ring homomorphism
  $\mathbb{F}_2((A)) \to \mathbb{F}_2((1/z))$ sending $a \mapsto P(a) \in \mathbb{F}_2[z]$,
  continuity on uniformly bounded-below subsets (and globally when $\deg P(a)$ is constant), and
  compatibility with infinite continued fractions.

## Source correspondence

In `article3.tex` (`arXiv:2301.09958v1`):

- Subsection 1.1 (`\label{ss:1}`, lines 221–254, Eqs. `\label{eq:cfm}` and `\label{eq:cfmn}`):
  `cfFinite`, `cfConv`, `cfInvStepMat`, `wordInvMat`, `cfMat`, `cf`, matrix ratio identities, and
  specialization `specializeAtInf` to `LaurentSeries (ZMod 2)`.
-/

public section

open scoped HahnSeries Matrix Polynomial

namespace Papers.arxiv_2301_09958

section ContinuedFractions

variable {A : Type*}

/-- Finite continued fraction $[w_0, w_1, \dots, w_{\ell-1}] \in \mathbb{F}_2((A))$ associated to
a finite word $w$ over $A$, with convention `cfFinite [] = 0`. -/
noncomputable def cfFinite : List A → (ZMod 2)⟦A →₀ ℤ⟧
  | [] => 0
  | [a] => formalVar a
  | a :: b :: rest => formalVar a + Ring.inverse (cfFinite (b :: rest))

@[simp, grind =] theorem cfFinite_nil : cfFinite ([] : List A) = 0 := by rfl
@[simp, grind =] theorem cfFinite_singleton (a : A) : cfFinite [a] = formalVar a := by rfl
@[simp, grind =]
theorem cfFinite_cons_cons (a b : A) (rest : List A) :
    cfFinite (a :: b :: rest) = formalVar a + Ring.inverse (cfFinite (b :: rest)) := by rfl

private lemma eq_ringInverse_of_mul_eq_one {R : Type*} [CommRing R] {x y : R} (hy : IsUnit y)
    (h : x * y = 1) : x = Ring.inverse y := by
  rw [← one_mul (Ring.inverse y), Ring.eq_mul_inverse_iff_mul_eq _ 1 y hy]; exact h

private theorem cfFinite_cons_props [Finite A] (a : A) (rest : List A) :
    cfFinite (a :: rest) - formalVar a ∈ Set.range (ofMvPowerSeries (A := A)) ∧
      (1 : WithTop ℤ) ≤ seriesVal (cfFinite (a :: rest) - formalVar a) ∧
      IsUnit (cfFinite (a :: rest)) ∧
      Ring.inverse (cfFinite (a :: rest)) ∈ Set.range (ofMvPowerSeries (A := A)) ∧
      seriesVal (Ring.inverse (cfFinite (a :: rest))) = 1 := by
  induction rest generalizing a with
  | nil =>
    have h0 : cfFinite [a] - formalVar a = 0 := sub_self _
    refine ⟨⟨0, by rw [h0, map_zero]⟩, by rw [h0, seriesVal_zero]; exact le_top,
      isUnit_formalVar a, ?_, ?_⟩
    · rw [cfFinite_singleton, ringInverse_formalVar, ← ofMvPowerSeries_X]; exact ⟨_, rfl⟩
    · rw [cfFinite_singleton, ringInverse_formalVar, seriesVal_invVar]
  | cons b tail ih =>
    rcases ih b with ⟨_, _, _, hinv_mem, hinv_val⟩
    have hsub : cfFinite (a :: b :: tail) - formalVar a = Ring.inverse (cfFinite (b :: tail)) :=
      add_sub_cancel_left _ _
    have h1 : (1 : WithTop ℤ) ≤ seriesVal (cfFinite (a :: b :: tail) - formalVar a) := by
      rw [hsub, hinv_val]
    have hmul_eq : invVar a * cfFinite (a :: b :: tail) =
        1 + invVar a * Ring.inverse (cfFinite (b :: tail)) := by
      rw [cfFinite_cons_cons, mul_add, invVar_mul_formalVar]
    rcases hinv_mem with ⟨f, hf⟩
    have hunit_mem : invVar a * cfFinite (a :: b :: tail) ∈
        Set.range (ofMvPowerSeries (A := A)) :=
      ⟨1 + MvPowerSeries.X a * f, by rw [map_add, map_one, map_mul, ofMvPowerSeries_X, hf, hmul_eq]⟩
    have htail_val : (2 : WithTop ℤ) ≤
        seriesVal (invVar a * Ring.inverse (cfFinite (b :: tail))) := by
      rw [seriesVal_mul, seriesVal_invVar, hinv_val]; decide
    have hunit_val : seriesVal (invVar a * cfFinite (a :: b :: tail)) = 0 := by
      rw [hmul_eq, seriesVal_add_eq_min_of_ne]
      · rw [seriesVal_one, min_eq_left (le_trans (by decide : (0 : WithTop ℤ) ≤ 2) htail_val)]
      · rw [seriesVal_one]; exact ne_of_lt (lt_of_lt_of_le (by decide : (0 : WithTop ℤ) < 2)
          htail_val)
    obtain ⟨hu_prod, hu_inv_mem, _, _⟩ :=
      isUnit_and_seriesVal_of_mem_range_ofMvPowerSeries hunit_mem hunit_val
    have hu_cf : IsUnit (cfFinite (a :: b :: tail)) := by
      have : cfFinite (a :: b :: tail) = formalVar a * (invVar a * cfFinite (a :: b :: tail)) := by
        rw [← mul_assoc, formalVar_mul_invVar, one_mul]
      rw [this]; exact (isUnit_formalVar a).mul hu_prod
    have hinv_cf : Ring.inverse (cfFinite (a :: b :: tail)) =
        invVar a * Ring.inverse (invVar a * cfFinite (a :: b :: tail)) := by
      symm; refine eq_ringInverse_of_mul_eq_one hu_cf ?_
      calc
        invVar a * Ring.inverse (invVar a * cfFinite (a :: b :: tail)) *
            cfFinite (a :: b :: tail)
            = Ring.inverse (invVar a * cfFinite (a :: b :: tail)) *
                (invVar a * cfFinite (a :: b :: tail)) := by ring
        _ = 1 := Ring.inverse_mul_cancel _ hu_prod
    rcases hu_inv_mem with ⟨g, hg⟩
    have hinv_cf_mem : Ring.inverse (cfFinite (a :: b :: tail)) ∈
        Set.range (ofMvPowerSeries (A := A)) :=
      ⟨MvPowerSeries.X a * g, by rw [map_mul, ofMvPowerSeries_X, hg, hinv_cf]⟩
    have hval_cf : seriesVal (cfFinite (a :: b :: tail)) = (-1 : ℤ) := by
      rw [cfFinite_cons_cons, seriesVal_add_eq_min_of_ne]
      · rw [seriesVal_formalVar, hinv_val]; rfl
      · rw [seriesVal_formalVar, hinv_val]; decide
    have hinv_cf_val : seriesVal (Ring.inverse (cfFinite (a :: b :: tail))) = 1 := by
      simpa using seriesVal_ringInverse_of_eq_coe hu_cf hval_cf
    exact ⟨hsub ▸ ⟨f, hf⟩, h1, hu_cf, hinv_cf_mem, hinv_cf_val⟩

theorem cfFinite_sub_formalVar_mem_range_ofMvPowerSeries [Finite A] (a : A) (rest : List A) :
    cfFinite (a :: rest) - formalVar a ∈ Set.range (ofMvPowerSeries (A := A)) :=
  (cfFinite_cons_props a rest).1

theorem one_le_seriesVal_cfFinite_sub_formalVar [Finite A] (a : A) (rest : List A) :
    (1 : WithTop ℤ) ≤ seriesVal (cfFinite (a :: rest) - formalVar a) :=
  (cfFinite_cons_props a rest).2.1

theorem isUnit_cfFinite_of_ne_nil [Finite A] {w : List A} (hw : w ≠ []) :
    IsUnit (cfFinite w) := by
  cases w with
  | nil => exact (hw rfl).elim
  | cons a rest => exact (cfFinite_cons_props a rest).2.2.1

theorem ringInverse_cfFinite_mem_range_ofMvPowerSeries [Finite A] (a : A) (rest : List A) :
    Ring.inverse (cfFinite (a :: rest)) ∈ Set.range (ofMvPowerSeries (A := A)) :=
  (cfFinite_cons_props a rest).2.2.2.1

theorem seriesVal_ringInverse_cfFinite_cons [Finite A] (a : A) (rest : List A) :
    seriesVal (Ring.inverse (cfFinite (a :: rest))) = 1 :=
  (cfFinite_cons_props a rest).2.2.2.2

theorem seriesVal_cfFinite_cons [Finite A] (a : A) (rest : List A) :
    seriesVal (cfFinite (a :: rest)) = (-1 : ℤ) := by
  have hu := (cfFinite_cons_props a rest).2.2.1
  have hinv := seriesVal_ringInverse_cfFinite_cons a rest
  have hsum := seriesVal_ringInverse_add_self hu
  have hne := hu.ne_zero
  rw [hinv, seriesVal_of_ne_zero hne, ← WithTop.coe_one, ← WithTop.coe_add] at hsum
  have hint := WithTop.coe_inj.mp (hsum.trans WithTop.coe_zero.symm)
  rw [seriesVal_of_ne_zero hne, WithTop.coe_inj]; omega

/-- The $n$-th continued fraction convergent $[u_0, u_1, \dots, u_n] \in \mathbb{F}_2((A))$ of an
infinite sequence $u : \mathbb{N} \to A$. -/
noncomputable def cfConv (u : ℕ → A) (n : ℕ) : (ZMod 2)⟦A →₀ ℤ⟧ :=
  cfFinite ((List.range (n + 1)).map u)

lemma cfConv_def (u : ℕ → A) (n : ℕ) :
    cfConv u n = cfFinite ((List.range (n + 1)).map u) := by rfl

@[simp, grind =]
theorem cfConv_zero (u : ℕ → A) : cfConv u 0 = formalVar (u 0) := by rfl

theorem cfConv_succ (u : ℕ → A) (n : ℕ) :
    cfConv u (n + 1) = formalVar (u 0) + Ring.inverse (cfConv (fun k ↦ u (k + 1)) n) := by
  have hrange : (List.range (n + 2)).map u =
      u 0 :: (List.range (n + 1)).map (fun k ↦ u (k + 1)) := by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
  rw [cfConv_def, hrange]
  cases hlist : (List.range (n + 1)).map (fun k ↦ u (k + 1)) with
  | nil => have := congrArg List.length hlist; simp at this
  | cons b rest => rw [cfFinite_cons_cons, cfConv_def, hlist]

theorem isUnit_cfConv [Finite A] (u : ℕ → A) (n : ℕ) : IsUnit (cfConv u n) :=
  isUnit_cfFinite_of_ne_nil (by simp)

theorem seriesVal_cfConv [Finite A] (u : ℕ → A) (n : ℕ) :
    seriesVal (cfConv u n) = (-1 : ℤ) := by
  have hrange : (List.range (n + 1)).map u = u 0 :: (List.range n).map (fun k ↦ u (k + 1)) := by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
  rw [cfConv_def, hrange]; exact seriesVal_cfFinite_cons _ _

/-- Inverse step matrix $\begin{pmatrix} 1 & x \\ x & 0 \end{pmatrix} \in M_2(R)$. -/
def cfInvStepMat {R : Type*} [Zero R] [One R] (x : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![1, x], ![x, 0]]

@[simp, grind =]
theorem cfInvStepMat_00 {R : Type*} [Zero R] [One R] (x : R) : cfInvStepMat x 0 0 = 1 := by rfl
@[simp, grind =]
theorem cfInvStepMat_01 {R : Type*} [Zero R] [One R] (x : R) : cfInvStepMat x 0 1 = x := by rfl
@[simp, grind =]
theorem cfInvStepMat_10 {R : Type*} [Zero R] [One R] (x : R) : cfInvStepMat x 1 0 = x := by rfl
@[simp, grind =]
theorem cfInvStepMat_11 {R : Type*} [Zero R] [One R] (x : R) : cfInvStepMat x 1 1 = 0 := by rfl

@[simp, grind =]
theorem det_cfInvStepMat {R : Type*} [CommRing R] (x : R) :
    (cfInvStepMat x).det = -(x ^ 2) := by rw [Matrix.det_fin_two]; simp [sq]

/-- Reverse-order word matrix
$S(1/w_{\ell-1}) \cdots S(1/w_0) \in M_2(\mathbb{F}_2((A)))$ for a finite word $w$ over $A$. -/
noncomputable def wordInvMat : List A → Matrix (Fin 2) (Fin 2) ((ZMod 2)⟦A →₀ ℤ⟧)
  | [] => 1
  | a :: rest => wordInvMat rest * cfInvStepMat (invVar a)

@[simp, grind =]
theorem wordInvMat_nil :
    wordInvMat ([] : List A) = (1 : Matrix (Fin 2) (Fin 2) ((ZMod 2)⟦A →₀ ℤ⟧)) := by rfl

@[simp, grind =]
theorem wordInvMat_cons (a : A) (rest : List A) :
    wordInvMat (a :: rest) = wordInvMat rest * cfInvStepMat (invVar a) := by rfl

theorem wordInvMat_singleton (a : A) : wordInvMat [a] = cfInvStepMat (invVar a) := by
  rw [wordInvMat_cons, wordInvMat_nil, one_mul]

theorem wordInvMat_append (w₁ w₂ : List A) :
    wordInvMat (w₁ ++ w₂) = wordInvMat w₂ * wordInvMat w₁ := by
  induction w₁ with
  | nil => simp
  | cons a rest ih => rw [List.cons_append, wordInvMat_cons, ih, wordInvMat_cons, Matrix.mul_assoc]

/-- The $n$-th convergent matrix $M_n = S(1/u_n) \cdots S(1/u_0) \in M_2(\mathbb{F}_2((A)))$. -/
noncomputable def cfMat (u : ℕ → A) (n : ℕ) : Matrix (Fin 2) (Fin 2) ((ZMod 2)⟦A →₀ ℤ⟧) :=
  wordInvMat ((List.range (n + 1)).map u)

lemma cfMat_def (u : ℕ → A) (n : ℕ) :
    cfMat u n = wordInvMat ((List.range (n + 1)).map u) := by rfl

@[simp, grind =]
theorem cfMat_zero (u : ℕ → A) : cfMat u 0 = cfInvStepMat (invVar (u 0)) :=
  wordInvMat_singleton (u 0)

theorem cfMat_succ (u : ℕ → A) (n : ℕ) :
    cfMat u (n + 1) = cfInvStepMat (invVar (u (n + 1))) * cfMat u n := by
  rw [cfMat_def, List.range_succ, List.map_append, List.map_singleton, wordInvMat_append,
    wordInvMat_singleton, cfMat_def]

theorem cfMat_succ_shift (u : ℕ → A) (n : ℕ) :
    cfMat u (n + 1) = cfMat (fun k ↦ u (k + 1)) n * cfInvStepMat (invVar (u 0)) := by
  have hrange : (List.range (n + 2)).map u =
      u 0 :: (List.range (n + 1)).map (fun k ↦ u (k + 1)) := by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
  rw [cfMat_def, hrange, wordInvMat_cons, cfMat_def]

private theorem wordInvMat_cons_props [Finite A] (a : A) (rest : List A) :
    wordInvMat (a :: rest) 0 0 ∈ Set.range (ofMvPowerSeries (A := A)) ∧
      seriesVal (wordInvMat (a :: rest) 0 0) = 0 ∧
      IsUnit (wordInvMat (a :: rest) 0 0) ∧
      wordInvMat (a :: rest) 0 1 ∈ Set.range (ofMvPowerSeries (A := A)) ∧
      seriesVal (wordInvMat (a :: rest) 0 1) = 1 ∧
      IsUnit (wordInvMat (a :: rest) 0 1) ∧
      cfFinite (a :: rest) =
        wordInvMat (a :: rest) 0 0 * Ring.inverse (wordInvMat (a :: rest) 0 1) ∧
      wordInvMat (a :: rest) 0 1 * Ring.inverse (wordInvMat (a :: rest) 0 0) =
        Ring.inverse (cfFinite (a :: rest)) := by
  induction rest generalizing a with
  | nil =>
    rw [wordInvMat_singleton, cfFinite_singleton]
    exact ⟨⟨1, map_one _⟩, by simp, isUnit_one, ⟨MvPowerSeries.X a, ofMvPowerSeries_X a⟩,
      by simp, isUnit_invVar a, by simp, by simp⟩
  | cons b tail ih =>
    rcases ih b with ⟨hm00_mem, hm00_val, hm00_unit, hm01_mem, hm01_val, _, _, hrec_b⟩
    have he00 : wordInvMat (a :: b :: tail) 0 0 =
        wordInvMat (b :: tail) 0 0 + wordInvMat (b :: tail) 0 1 * invVar a := by
      simp [wordInvMat_cons, Matrix.mul_apply, Fin.sum_univ_two]
    have he01 : wordInvMat (a :: b :: tail) 0 1 = wordInvMat (b :: tail) 0 0 * invVar a := by
      simp [wordInvMat_cons, Matrix.mul_apply, Fin.sum_univ_two]
    rcases hm00_mem with ⟨p00, hp00⟩; rcases hm01_mem with ⟨p01, hp01⟩
    have hn00_mem : wordInvMat (a :: b :: tail) 0 0 ∈ Set.range (ofMvPowerSeries (A := A)) :=
      ⟨p00 + p01 * MvPowerSeries.X a, by
        rw [map_add, map_mul, ofMvPowerSeries_X, hp00, hp01, he00]⟩
    have hprod_val : seriesVal (wordInvMat (b :: tail) 0 1 * invVar a) = 2 := by
      rw [seriesVal_mul, hm01_val, seriesVal_invVar]; decide
    have hn00_val : seriesVal (wordInvMat (a :: b :: tail) 0 0) = 0 := by
      rw [he00, seriesVal_add_eq_min_of_ne]
      · rw [hm00_val, hprod_val]; rfl
      · rw [hm00_val, hprod_val]; decide
    have hn00_unit := (isUnit_and_seriesVal_of_mem_range_ofMvPowerSeries hn00_mem hn00_val).1
    have hn01_mem : wordInvMat (a :: b :: tail) 0 1 ∈ Set.range (ofMvPowerSeries (A := A)) :=
      ⟨p00 * MvPowerSeries.X a, by rw [map_mul, ofMvPowerSeries_X, hp00, he01]⟩
    have hn01_val : seriesVal (wordInvMat (a :: b :: tail) 0 1) = 1 := by
      rw [he01, seriesVal_mul, hm00_val, seriesVal_invVar, zero_add]
    have hn01_unit : IsUnit (wordInvMat (a :: b :: tail) 0 1) :=
      he01 ▸ hm00_unit.mul (isUnit_invVar a)
    have hcf_step : cfFinite (a :: b :: tail) =
        wordInvMat (a :: b :: tail) 0 0 * Ring.inverse (wordInvMat (a :: b :: tail) 0 1) := by
      have hmul_rhs : (formalVar a + Ring.inverse (cfFinite (b :: tail))) *
          wordInvMat (a :: b :: tail) 0 1 = wordInvMat (a :: b :: tail) 0 0 := by
        rw [← hrec_b, he01, he00, add_mul]
        have h1 : formalVar a * (wordInvMat (b :: tail) 0 0 * invVar a) =
            wordInvMat (b :: tail) 0 0 := by
          calc
            formalVar a * (wordInvMat (b :: tail) 0 0 * invVar a)
                = wordInvMat (b :: tail) 0 0 * (formalVar a * invVar a) := by ring
            _ = wordInvMat (b :: tail) 0 0 := by rw [formalVar_mul_invVar, mul_one]
        have h2 : wordInvMat (b :: tail) 0 1 * Ring.inverse (wordInvMat (b :: tail) 0 0) *
            (wordInvMat (b :: tail) 0 0 * invVar a) =
            wordInvMat (b :: tail) 0 1 * invVar a := by
          calc
            wordInvMat (b :: tail) 0 1 * Ring.inverse (wordInvMat (b :: tail) 0 0) *
                (wordInvMat (b :: tail) 0 0 * invVar a)
                = wordInvMat (b :: tail) 0 1 *
                    (Ring.inverse (wordInvMat (b :: tail) 0 0) * wordInvMat (b :: tail) 0 0) *
                    invVar a := by ring
            _ = wordInvMat (b :: tail) 0 1 * invVar a := by
                rw [Ring.inverse_mul_cancel _ hm00_unit, mul_one]
        rw [h1, h2]
      rw [cfFinite_cons_cons, ← hmul_rhs, mul_assoc, Ring.mul_inverse_cancel _ hn01_unit, mul_one]
    have hrec_step : wordInvMat (a :: b :: tail) 0 1 *
        Ring.inverse (wordInvMat (a :: b :: tail) 0 0) =
        Ring.inverse (cfFinite (a :: b :: tail)) := by
      refine eq_ringInverse_of_mul_eq_one (isUnit_cfFinite_of_ne_nil (List.cons_ne_nil _ _)) ?_
      rw [hcf_step]
      calc
        wordInvMat (a :: b :: tail) 0 1 * Ring.inverse (wordInvMat (a :: b :: tail) 0 0) *
            (wordInvMat (a :: b :: tail) 0 0 * Ring.inverse (wordInvMat (a :: b :: tail) 0 1))
            = (wordInvMat (a :: b :: tail) 0 1 *
                Ring.inverse (wordInvMat (a :: b :: tail) 0 1)) *
              (Ring.inverse (wordInvMat (a :: b :: tail) 0 0) *
                wordInvMat (a :: b :: tail) 0 0) := by ring
        _ = 1 := by
            rw [Ring.mul_inverse_cancel _ hn01_unit, Ring.inverse_mul_cancel _ hn00_unit, mul_one]
    exact ⟨hn00_mem, hn00_val, hn00_unit, hn01_mem, hn01_val, hn01_unit, hcf_step, hrec_step⟩

/-- For every word $w$, all entries of `wordInvMat w` lie in
$\mathrm{range}(\mathrm{ofMvPowerSeries})$, `(wordInvMat w) 0 0` has valuation $0$ and is a unit,
and when $w \ne []$ every off-$(0,0)$ entry has valuation $\ge 1$. -/
theorem wordInvMat_entries_mem_and_seriesVal [Finite A] (w : List A) :
    (∀ i j, wordInvMat w i j ∈ Set.range (ofMvPowerSeries (A := A))) ∧
      seriesVal (wordInvMat w 0 0) = 0 ∧
      IsUnit (wordInvMat w 0 0) ∧
      (w ≠ [] → ∀ i j, (i, j) ≠ ((0 : Fin 2), (0 : Fin 2)) →
        (1 : WithTop ℤ) ≤ seriesVal (wordInvMat w i j)) := by
  induction w with
  | nil =>
    refine ⟨fun i j ↦ ?_, by simp, isUnit_one, fun h ↦ (h rfl).elim⟩
    fin_cases i <;> fin_cases j <;>
      [exact ⟨1, map_one _⟩; exact ⟨0, map_zero _⟩;
       exact ⟨0, map_zero _⟩; exact ⟨1, map_one _⟩]
  | cons a rest ih =>
    rcases ih with ⟨hmem, _, _, hoff⟩
    have hprops := wordInvMat_cons_props a rest
    refine ⟨fun i j ↦ ?_, hprops.2.1, hprops.2.2.1, fun _ i j hij ↦ ?_⟩
    · rcases hmem i 0 with ⟨pi0, hpi0⟩; rcases hmem i 1 with ⟨pi1, hpi1⟩
      fin_cases j
      · exact ⟨pi0 + pi1 * MvPowerSeries.X a, by
          simp [wordInvMat_cons, Matrix.mul_apply, Fin.sum_univ_two, hpi0, hpi1]⟩
      · exact ⟨pi0 * MvPowerSeries.X a, by
          simp [wordInvMat_cons, Matrix.mul_apply, Fin.sum_univ_two, hpi0]⟩
    · fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · change (1 : WithTop ℤ) ≤ seriesVal (wordInvMat (a :: rest) 0 1)
        rw [hprops.2.2.2.2.1]
      · change (1 : WithTop ℤ) ≤ seriesVal (wordInvMat (a :: rest) 1 0)
        have he10 : wordInvMat (a :: rest) 1 0 =
            wordInvMat rest 1 0 + wordInvMat rest 1 1 * invVar a := by
          simp [wordInvMat_cons, Matrix.mul_apply, Fin.sum_univ_two]
        rw [he10]
        by_cases hr : rest = []
        · subst hr; simp
        · refine le_trans (le_min (hoff hr 1 0 (by decide)) ?_) (min_seriesVal_le_seriesVal_add _ _)
          rw [seriesVal_mul, seriesVal_invVar]
          have h11 := zero_le_seriesVal_of_mem_range_ofMvPowerSeries (hmem 1 1)
          have hle := add_le_add h11 (le_rfl : (1 : WithTop ℤ) ≤ 1)
          rwa [zero_add] at hle
      · change (1 : WithTop ℤ) ≤ seriesVal (wordInvMat (a :: rest) 1 1)
        have he11 : wordInvMat (a :: rest) 1 1 = wordInvMat rest 1 0 * invVar a := by
          simp [wordInvMat_cons, Matrix.mul_apply, Fin.sum_univ_two]
        rw [he11, seriesVal_mul, seriesVal_invVar]
        have h10 := zero_le_seriesVal_of_mem_range_ofMvPowerSeries (hmem 1 0)
        have hle := add_le_add h10 (le_rfl : (1 : WithTop ℤ) ≤ 1)
        rwa [zero_add] at hle

theorem isUnit_wordInvMat_00 [Finite A] (w : List A) : IsUnit (wordInvMat w 0 0) :=
  (wordInvMat_entries_mem_and_seriesVal w).2.2.1

theorem isUnit_wordInvMat_01 [Finite A] {w : List A} (hw : w ≠ []) :
    IsUnit (wordInvMat w 0 1) := by
  cases w with
  | nil => exact (hw rfl).elim
  | cons a rest => exact (wordInvMat_cons_props a rest).2.2.2.2.2.1

/-- Matrix formula for a nonempty finite continued fraction:
$[w_0, \dots, w_{\ell-1}] = M_{0,0} \cdot M_{0,1}^{-1}$. -/
theorem cfFinite_eq_wordInvMat_div [Finite A] {w : List A} (hw : w ≠ []) :
    cfFinite w = wordInvMat w 0 0 * Ring.inverse (wordInvMat w 0 1) := by
  cases w with
  | nil => exact (hw rfl).elim
  | cons a rest => exact (wordInvMat_cons_props a rest).2.2.2.2.2.2.1

/-- Reciprocal matrix formula for a nonempty finite continued fraction:
$M_{0,1} \cdot M_{0,0}^{-1} = [w_0, \dots, w_{\ell-1}]^{-1}$. -/
theorem wordInvMat_div_eq_ringInverse_cfFinite [Finite A] {w : List A} (hw : w ≠ []) :
    wordInvMat w 0 1 * Ring.inverse (wordInvMat w 0 0) = Ring.inverse (cfFinite w) := by
  cases w with
  | nil => exact (hw rfl).elim
  | cons a rest => exact (wordInvMat_cons_props a rest).2.2.2.2.2.2.2

theorem isUnit_cfMat_00 [Finite A] (u : ℕ → A) (n : ℕ) : IsUnit (cfMat u n 0 0) :=
  isUnit_wordInvMat_00 _

theorem isUnit_cfMat_01 [Finite A] (u : ℕ → A) (n : ℕ) : IsUnit (cfMat u n 0 1) :=
  isUnit_wordInvMat_01 (by simp)

/-- Repaired convergent-matrix quotient formula:
$[u_0, \dots, u_n] = M_{n,0,0} \cdot M_{n,0,1}^{-1}$. -/
theorem cfConv_eq_cfMat_div [Finite A] (u : ℕ → A) (n : ℕ) :
    cfConv u n = cfMat u n 0 0 * Ring.inverse (cfMat u n 0 1) :=
  cfFinite_eq_wordInvMat_div (by simp)

/-- Reciprocal convergent-matrix quotient formula:
$M_{n,0,1} \cdot M_{n,0,0}^{-1} = [u_0, \dots, u_n]^{-1}$. -/
theorem ringInverse_cfConv_eq_cfMat_div [Finite A] (u : ℕ → A) (n : ℕ) :
    cfMat u n 0 1 * Ring.inverse (cfMat u n 0 0) = Ring.inverse (cfConv u n) :=
  wordInvMat_div_eq_ringInverse_cfFinite (by simp)

/-- Concrete standing-assumption counterexample on the binary alphabet $A = \mathrm{Fin}\, 2$ for
the alternating sequence $u_n = n \bmod 2$, witnessing that the literal matrix ratio
$M_{n,0,1} / M_{n,0,0}$ does not equal $[u_0, \dots, u_n]$ at $n = 0$ or $n = 1$ (it equals the
reciprocal $[u_0, \dots, u_n]^{-1}$). -/
theorem cfMat_ratio_ne_cfConv_counterexample :
    let u : ℕ → Fin 2 := fun n ↦ if n % 2 = 0 then 0 else 1
    cfMat u 0 0 1 * Ring.inverse (cfMat u 0 0 0) ≠ cfConv u 0 ∧
      cfMat u 1 0 1 * Ring.inverse (cfMat u 1 0 0) ≠ cfConv u 1 := by
  intro u; constructor <;> intro h
  · have hv := congrArg seriesVal h
    rw [ringInverse_cfConv_eq_cfMat_div, seriesVal_cfConv,
      seriesVal_ringInverse_of_eq_coe (isUnit_cfConv u 0) (seriesVal_cfConv u 0)] at hv
    exact absurd (WithTop.coe_inj.mp hv) (by omega)
  · have hv := congrArg seriesVal h
    rw [ringInverse_cfConv_eq_cfMat_div, seriesVal_cfConv,
      seriesVal_ringInverse_of_eq_coe (isUnit_cfConv u 1) (seriesVal_cfConv u 1)] at hv
    exact absurd (WithTop.coe_inj.mp hv) (by omega)

@[simp, grind =]
theorem det_wordInvMat (w : List A) :
    (wordInvMat w).det = (w.map fun a ↦ (invVar a) ^ 2).prod := by
  induction w with
  | nil => simp
  | cons a rest ih =>
    rw [wordInvMat_cons, Matrix.det_mul, ih, det_cfInvStepMat, CharTwo.neg_eq, List.map_cons,
      List.prod_cons, mul_comm]

theorem seriesVal_det_wordInvMat [Finite A] (w : List A) :
    seriesVal (wordInvMat w).det = ((2 * (w.length : ℤ) : ℤ) : WithTop ℤ) := by
  induction w with
  | nil => simp
  | cons a rest ih =>
    rw [wordInvMat_cons, Matrix.det_mul, seriesVal_mul, ih, det_cfInvStepMat, seriesVal_neg,
      seriesVal_pow, seriesVal_invVar, List.length_cons]
    have h2 : (2 : ℕ) • (1 : WithTop ℤ) = ((2 : ℤ) : WithTop ℤ) := by decide
    rw [h2, ← WithTop.coe_add, WithTop.coe_inj]; omega

/-- Exact valuation bound on consecutive continued fraction convergents:
$\mathrm{val}([u_0, \dots, u_{n+1}] - [u_0, \dots, u_n]) = 2n + 1$ (and hence $\ge 2n + 1$). -/
theorem seriesVal_cfConv_succ_sub_cfConv [Finite A] (u : ℕ → A) (n : ℕ) :
    seriesVal (cfConv u (n + 1) - cfConv u n) = ((2 * (n : ℤ) + 1 : ℤ) : WithTop ℤ) := by
  induction n generalizing u with
  | zero =>
    rw [cfConv_succ, cfConv_zero, cfConv_zero, add_sub_cancel_left, ringInverse_formalVar,
      seriesVal_invVar]; rfl
  | succ m ih =>
    let u' : ℕ → A := fun k ↦ u (k + 1)
    have hdiff : cfConv u (m + 2) - cfConv u (m + 1) =
        Ring.inverse (cfConv u' (m + 1)) - Ring.inverse (cfConv u' m) := by
      rw [cfConv_succ u (m + 1), cfConv_succ u m]; ring
    have hu1 := isUnit_cfConv u' (m + 1); have hu0 := isUnit_cfConv u' m
    have hv1 := seriesVal_ringInverse_of_eq_coe hu1 (seriesVal_cfConv u' (m + 1))
    have hv0 := seriesVal_ringInverse_of_eq_coe hu0 (seriesVal_cfConv u' m)
    rw [hdiff, seriesVal_ringInverse_sub_ringInverse hu1 hu0, ih u', hv1, hv0]
    simp only [neg_neg, ← WithTop.coe_add, WithTop.coe_inj]; omega

theorem le_seriesVal_cfConv_succ_sub_cfConv [Finite A] (u : ℕ → A) (n : ℕ) :
    ((2 * (n : ℤ) + 1 : ℤ) : WithTop ℤ) ≤ seriesVal (cfConv u (n + 1) - cfConv u n) := by
  rw [seriesVal_cfConv_succ_sub_cfConv]

private theorem exists_cf_limit [Finite A] (u : ℕ → A) :
    ∃ ξ : (ZMod 2)⟦A →₀ ℤ⟧, Filter.Tendsto (cfConv u) Filter.atTop (nhds ξ) ∧
      ξ - formalVar (u 0) ∈ Set.range (ofMvPowerSeries (A := A)) := by
  let F : ℕ → (ZMod 2)⟦A →₀ ℤ⟧ := fun n ↦ cfConv u n - formalVar (u 0)
  have hmem : ∀ n, F n ∈ Set.range (ofMvPowerSeries (A := A)) := fun n ↦ by
    have hrange : (List.range (n + 1)).map u = u 0 :: (List.range n).map (fun k ↦ u (k + 1)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
    dsimp only [F]; rw [cfConv_def, hrange]
    exact cfFinite_sub_formalVar_mem_range_ofMvPowerSeries _ _
  have hcauchy : ∀ M : ℤ, ∃ N : ℕ, ∀ k ≥ N, (M : WithTop ℤ) ≤ seriesVal (F (k + 1) - F k) := by
    intro M; refine ⟨M.toNat, fun k hk ↦ ?_⟩
    have hsub : F (k + 1) - F k = cfConv u (k + 1) - cfConv u k := by dsimp only [F]; ring
    rw [hsub, seriesVal_cfConv_succ_sub_cfConv, WithTop.coe_le_coe]; omega
  obtain ⟨L, hL_mem, hL_lim⟩ := exists_tendsto_mem_range_ofMvPowerSeries hmem hcauchy
  refine ⟨L + formalVar (u 0), ?_, by simpa using hL_mem⟩
  have hconv : (fun n ↦ F n + formalVar (u 0)) = cfConv u := funext fun n ↦ sub_add_cancel _ _
  rw [← hconv]; exact hL_lim.add tendsto_const_nhds

/-- The infinite continued fraction $\mathrm{CF}(\mathbf{u}) = [u_0, u_1, \dots] \in
\mathbb{F}_2((A))$, defined as the ultrametric limit of the convergents `cfConv u n`. -/
noncomputable def cf [Finite A] (u : ℕ → A) : (ZMod 2)⟦A →₀ ℤ⟧ :=
  (exists_cf_limit u).choose

/-- The convergents $[u_0, \dots, u_n]$ converge to $\mathrm{CF}(\mathbf{u})$ in the ultrametric
topology on $\mathbb{F}_2((A))$. -/
theorem tendsto_cfConv [Finite A] (u : ℕ → A) :
    Filter.Tendsto (cfConv u) Filter.atTop (nhds (cf u)) :=
  (exists_cf_limit u).choose_spec.1

theorem cf_sub_formalVar_mem_range_ofMvPowerSeries [Finite A] (u : ℕ → A) :
    cf u - formalVar (u 0) ∈ Set.range (ofMvPowerSeries (A := A)) :=
  (exists_cf_limit u).choose_spec.2

/-- Exact valuation bound between $\mathrm{CF}(\mathbf{u})$ and its $n$-th convergent:
$\mathrm{val}(\mathrm{CF}(\mathbf{u}) - [u_0, \dots, u_n]) \ge 2n + 1$. -/
theorem le_seriesVal_cf_sub_cfConv [Finite A] (u : ℕ → A) (n : ℕ) :
    ((2 * (n : ℤ) + 1 : ℤ) : WithTop ℤ) ≤ seriesVal (cf u - cfConv u n) := by
  have hstep : ∀ k ≥ n,
      ((2 * (n : ℤ) + 1 : ℤ) : WithTop ℤ) ≤ seriesVal (cfConv u k - cfConv u n) := by
    intro k hnk
    induction k, hnk using Nat.le_induction with
    | base => simp
    | succ k _ ih =>
      have hsplit : cfConv u (k + 1) - cfConv u n =
          (cfConv u (k + 1) - cfConv u k) + (cfConv u k - cfConv u n) := by ring
      rw [hsplit]
      refine le_trans (le_min ?_ ih) (min_seriesVal_le_seriesVal_add _ _)
      rw [seriesVal_cfConv_succ_sub_cfConv, WithTop.coe_le_coe]; omega
  obtain ⟨N, hN⟩ := (tendsto_iff_seriesVal_sub_tendsto_top.mp (tendsto_cfConv u))
    (2 * (n : ℤ) + 1)
  let K := max n N
  have hsplit : cf u - cfConv u n = -(cfConv u K - cf u) + (cfConv u K - cfConv u n) := by ring
  rw [hsplit]
  refine le_trans (le_min ?_ (hstep K (le_max_left _ _))) (min_seriesVal_le_seriesVal_add _ _)
  rw [seriesVal_neg]; exact hN K (le_max_right _ _)

/-- Exact valuation $\mathrm{val}(\mathrm{CF}(\mathbf{u})) = -1$. -/
@[simp, grind =]
theorem seriesVal_cf [Finite A] (u : ℕ → A) : seriesVal (cf u) = ((-1 : ℤ) : WithTop ℤ) := by
  have herr := le_seriesVal_cf_sub_cfConv u 0
  rw [cfConv_zero] at herr
  have hsum : cf u = formalVar (u 0) + (cf u - formalVar (u 0)) := by ring
  have hlt : seriesVal (formalVar (u 0)) < seriesVal (cf u - formalVar (u 0)) := by
    rw [seriesVal_formalVar]
    exact lt_of_lt_of_le (by decide : (-1 : WithTop ℤ) < ((2 * (0 : ℤ) + 1 : ℤ) : WithTop ℤ)) herr
  rw [hsum, seriesVal_add_eq_min_of_ne (ne_of_lt hlt), min_eq_left hlt.le, seriesVal_formalVar]
  rfl

/-- Every infinite continued fraction $\mathrm{CF}(\mathbf{u})$ is a unit in $\mathbb{F}_2((A))$. -/
theorem isUnit_cf [Finite A] (u : ℕ → A) : IsUnit (cf u) := by
  rcases cf_sub_formalVar_mem_range_ofMvPowerSeries u with ⟨f, hf⟩
  have h1 : (1 : WithTop ℤ) ≤ seriesVal (cf u - formalVar (u 0)) := by
    simpa [cfConv_zero] using le_seriesVal_cf_sub_cfConv u 0
  have hmul : invVar (u 0) * cf u = 1 + invVar (u 0) * (cf u - formalVar (u 0)) := by
    calc
      invVar (u 0) * cf u = invVar (u 0) * (formalVar (u 0) + (cf u - formalVar (u 0))) := by ring
      _ = 1 + invVar (u 0) * (cf u - formalVar (u 0)) := by rw [mul_add, invVar_mul_formalVar]
  have hmem : invVar (u 0) * cf u ∈ Set.range (ofMvPowerSeries (A := A)) :=
    ⟨1 + MvPowerSeries.X (u 0) * f, by
      rw [map_add, map_one, map_mul, ofMvPowerSeries_X, hf, hmul]⟩
  have htail : (2 : WithTop ℤ) ≤ seriesVal (invVar (u 0) * (cf u - formalVar (u 0))) := by
    rw [seriesVal_mul, seriesVal_invVar]
    exact le_trans (by decide : (2 : WithTop ℤ) ≤ 1 + 1) (add_le_add_right h1 1)
  have hval0 : seriesVal (invVar (u 0) * cf u) = 0 := by
    rw [hmul, seriesVal_add_eq_min_of_ne]
    · rw [seriesVal_one, min_eq_left (le_trans (by decide : (0 : WithTop ℤ) ≤ 2) htail)]
    · rw [seriesVal_one]; exact ne_of_lt (lt_of_lt_of_le (by decide : (0 : WithTop ℤ) < 2) htail)
  have hu_prod := (isUnit_and_seriesVal_of_mem_range_ofMvPowerSeries hmem hval0).1
  have heq : cf u = formalVar (u 0) * (invVar (u 0) * cf u) := by
    rw [← mul_assoc, formalVar_mul_invVar, one_mul]
  rw [heq]; exact (isUnit_formalVar (u 0)).mul hu_prod

/-- Shift equation $\mathrm{CF}(\mathbf{u}) = u_0 + \mathrm{CF}(\mathbf{u}_{\ge 1})^{-1}$. -/
theorem cf_eq_formalVar_add_inv_shift [Finite A] (u : ℕ → A) :
    cf u = formalVar (u 0) + Ring.inverse (cf (fun k ↦ u (k + 1))) := by
  let u' : ℕ → A := fun k ↦ u (k + 1)
  have hinv_lim : Filter.Tendsto (fun n ↦ Ring.inverse (cfConv u' n)) Filter.atTop
      (nhds (Ring.inverse (cf u'))) :=
    tendsto_ringInverse_of_isUnit (isUnit_cf u')
      (Filter.Eventually.of_forall fun n ↦ isUnit_cfConv u' n) (tendsto_cfConv u')
  have hrhs : Filter.Tendsto (fun n ↦ formalVar (u 0) + Ring.inverse (cfConv u' n)) Filter.atTop
      (nhds (formalVar (u 0) + Ring.inverse (cf u'))) :=
    tendsto_const_nhds.add hinv_lim
  have hlhs : Filter.Tendsto (fun n ↦ cfConv u (n + 1)) Filter.atTop (nhds (cf u)) :=
    (tendsto_cfConv u).comp (Filter.tendsto_add_atTop_nat 1)
  rw [funext (cfConv_succ u)] at hlhs
  exact tendsto_nhds_unique hlhs hrhs

/-- Subsequence convergence of the repaired matrix quotient
$M_{n_k,0,0} \cdot M_{n_k,0,1}^{-1} \to \mathrm{CF}(\mathbf{u})$ and its reciprocal
$M_{n_k,0,1} \cdot M_{n_k,0,0}^{-1} \to \mathrm{CF}(\mathbf{u})^{-1}$ along any index sequence
$n_k \to \infty$. -/
theorem tendsto_cfMat_div_subseq [Finite A] (u : ℕ → A) {ns : ℕ → ℕ}
    (hns : Filter.Tendsto ns Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun k ↦ cfMat u (ns k) 0 0 * Ring.inverse (cfMat u (ns k) 0 1))
      Filter.atTop (nhds (cf u)) ∧
    Filter.Tendsto (fun k ↦ cfMat u (ns k) 0 1 * Ring.inverse (cfMat u (ns k) 0 0))
      Filter.atTop (nhds (Ring.inverse (cf u))) := by
  have h1 : Filter.Tendsto (fun k ↦ cfConv u (ns k)) Filter.atTop (nhds (cf u)) :=
    (tendsto_cfConv u).comp hns
  have h2 : Filter.Tendsto (fun k ↦ Ring.inverse (cfConv u (ns k))) Filter.atTop
      (nhds (Ring.inverse (cf u))) :=
    tendsto_ringInverse_of_isUnit (isUnit_cf u)
      (Filter.Eventually.of_forall fun k ↦ isUnit_cfConv u (ns k)) h1
  exact ⟨by simpa only [← cfConv_eq_cfMat_div] using h1,
    by simpa only [← ringInverse_cfConv_eq_cfMat_div] using h2⟩

/-- If a subsequence of convergent matrices $M_{n_k}$ converges entrywise to $M_\infty$ with
$M_{\infty,0,1} \ne 0$, then in $\mathrm{Frac}(\mathbb{F}_2((A)))$ one has
$\mathrm{CF}(\mathbf{u}) = M_{\infty,0,0} / M_{\infty,0,1}$. -/
theorem toSeriesFrac_cf_eq_div_of_tendsto_cfMat [Finite A] (u : ℕ → A) {ns : ℕ → ℕ}
    (hns : Filter.Tendsto ns Filter.atTop Filter.atTop)
    {m00 m01 : (ZMod 2)⟦A →₀ ℤ⟧} (hm01_ne : m01 ≠ 0)
    (h00 : Filter.Tendsto (fun k ↦ cfMat u (ns k) 0 0) Filter.atTop (nhds m00))
    (h01 : Filter.Tendsto (fun k ↦ cfMat u (ns k) 0 1) Filter.atTop (nhds m01)) :
    toSeriesFrac (cf u) = toSeriesFrac m00 / toSeriesFrac m01 := by
  have hprod_lim : Filter.Tendsto (fun k ↦ cfConv u (ns k) * cfMat u (ns k) 0 1) Filter.atTop
      (nhds (cf u * m01)) := ((tendsto_cfConv u).comp hns).mul h01
  have hprod_eq : (fun k ↦ cfConv u (ns k) * cfMat u (ns k) 0 1) =
      fun k ↦ cfMat u (ns k) 0 0 := funext fun k ↦ by
    rw [cfConv_eq_cfMat_div, mul_assoc, Ring.inverse_mul_cancel _ (isUnit_cfMat_01 u (ns k)),
      mul_one]
  rw [hprod_eq] at hprod_lim
  have heq : cf u * m01 = m00 := tendsto_nhds_unique hprod_lim h00
  rw [eq_div_iff (mt toSeriesFrac_eq_zero_iff.mp hm01_ne), ← map_mul, heq]

end ContinuedFractions

section Specialization

variable {A : Type*}

private lemma zmod_two_eq_zero_or_one' (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x; exacts [Or.inl rfl, Or.inr rfl]

private noncomputable def specMonomial (P : A → Polynomial (ZMod 2)) (n : A →₀ ℤ) :
    LaurentSeries (ZMod 2) :=
  n.prod fun a k ↦ (LaurentSeries.polyAtInf (P a)) ^ (-k)

private theorem specMonomial_zero (P : A → Polynomial (ZMod 2)) :
    specMonomial P 0 = 1 := by simp [specMonomial]

private theorem specMonomial_eq_univ_prod [Fintype A] (P : A → Polynomial (ZMod 2))
    (n : A →₀ ℤ) :
    specMonomial P n = ∏ a : A, (LaurentSeries.polyAtInf (P a)) ^ (-n a) :=
  Finsupp.prod_fintype _ _ fun _ ↦ by simp

private theorem specMonomial_add [Finite A] (P : A → Polynomial (ZMod 2))
    (hP : ∀ a, 1 ≤ (P a).natDegree) (m n : A →₀ ℤ) :
    specMonomial P (m + n) = specMonomial P m * specMonomial P n := by
  cases nonempty_fintype A
  have hne : ∀ a, LaurentSeries.polyAtInf (P a) ≠ 0 := fun a ↦
    mt LaurentSeries.polyAtInf_eq_zero_iff.mp fun h0 ↦ by
      have := hP a; rw [h0, Polynomial.natDegree_zero] at this; omega
  simp only [specMonomial_eq_univ_prod, Finsupp.add_apply, neg_add, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun a _ ↦ zpow_add₀ (hne a) (-m a) (-n a)

private theorem order_specMonomial [Fintype A] (P : A → Polynomial (ZMod 2))
    (hP : ∀ a, 1 ≤ (P a).natDegree) (n : A →₀ ℤ) :
    specMonomial P n ≠ 0 ∧
      (specMonomial P n).order = ∑ a : A, n a * ((P a).natDegree : ℤ) := by
  classical
  rw [specMonomial_eq_univ_prod]
  have hP_ne : ∀ a, P a ≠ 0 := fun a h0 ↦ by
    have := hP a; rw [h0, Polynomial.natDegree_zero] at this; omega
  have hAtInf_ne : ∀ a, LaurentSeries.polyAtInf (P a) ≠ 0 := fun a ↦
    mt LaurentSeries.polyAtInf_eq_zero_iff.mp (hP_ne a)
  have hterm : ∀ s : Finset A,
      (∏ a ∈ s, (LaurentSeries.polyAtInf (P a)) ^ (-n a)) ≠ 0 ∧
        (∏ a ∈ s, (LaurentSeries.polyAtInf (P a)) ^ (-n a)).order =
          ∑ a ∈ s, n a * ((P a).natDegree : ℤ) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have hz_ne : (LaurentSeries.polyAtInf (P a)) ^ (-n a) ≠ 0 := zpow_ne_zero _ (hAtInf_ne a)
      have hz_ord : ((LaurentSeries.polyAtInf (P a)) ^ (-n a)).order =
          n a * ((P a).natDegree : ℤ) := by
        have h2 : (1 : ℝ) < 2 := by norm_num
        have habs : LaurentSeries.infAbs 2 ((LaurentSeries.polyAtInf (P a)) ^ (-n a)) =
            (2 : ℝ) ^ (-(n a * ((P a).natDegree : ℤ))) := by
          rcases Int.eq_nat_or_neg (-n a) with ⟨k, hk | hk⟩
          · rw [hk, zpow_natCast, LaurentSeries.infAbs_pow h2,
              LaurentSeries.infAbs_polyAtInf (hP_ne a), ← pow_mul, ← zpow_natCast]
            have hnk : (n a : ℤ) = -(k : ℤ) := by omega
            rw [hnk]; simp [mul_comm]
          · rw [hk, zpow_neg, zpow_natCast, LaurentSeries.infAbs_inv h2,
              LaurentSeries.infAbs_pow h2, LaurentSeries.infAbs_polyAtInf (hP_ne a),
              ← pow_mul, ← zpow_natCast, ← zpow_neg]
            have hnk : (n a : ℤ) = (k : ℤ) := by omega
            rw [hnk]; simp [mul_comm]
        rw [LaurentSeries.infAbs_of_ne_zero hz_ne] at habs
        have hinj := (zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2)
          (by norm_num : (2 : ℝ) ≠ 1)) habs
        omega
      refine ⟨mul_ne_zero hz_ne ih.1, ?_⟩
      rw [HahnSeries.order_mul hz_ne ih.1, hz_ord, ih.2]
  exact hterm Finset.univ

private noncomputable def specSummableFamily [Finite A] (P : A → Polynomial (ZMod 2))
    (hP : ∀ a, 1 ≤ (P a).natDegree) (φ : (ZMod 2)⟦A →₀ ℤ⟧) :
    HahnSeries.SummableFamily ℤ (ZMod 2) (A →₀ ℤ) where
  toFun n := HahnSeries.C (φ.coeff n) * specMonomial P n
  isPWO_iUnion_support' := by
    cases nonempty_fintype A
    obtain ⟨B, hB⟩ := exists_coord_lower_bound φ
    let B₀ : ℤ := min B 0; let M : ℕ := ∑ a : A, (P a).natDegree; let lb : ℤ := B₀ * (M : ℤ)
    have hIci : (Set.Ici lb).IsPWO := by
      have heq : Set.Ici lb = (fun k : ℕ ↦ lb + (k : ℤ)) '' Set.univ := by
        ext z; simp only [Set.mem_Ici, Set.mem_image, Set.mem_univ, true_and]
        exact ⟨fun hz ↦ ⟨(z - lb).toNat, by omega⟩, fun ⟨k, hk⟩ ↦ by omega⟩
      rw [heq]
      exact (Set.isPWO_of_wellQuasiOrderedLE Set.univ).image_of_monotone fun _ _ _ ↦ by omega
    refine hIci.mono (Set.iUnion_subset fun n z hz ↦ ?_)
    rw [HahnSeries.mem_support] at hz
    have hcn : φ.coeff n ≠ 0 := fun h0 ↦ hz (by simp [h0])
    rw [(zmod_two_eq_zero_or_one' (φ.coeff n)).resolve_left hcn, map_one, one_mul] at hz
    have hord_le := HahnSeries.order_le_of_coeff_ne_zero hz
    rw [(order_specMonomial P hP n).2] at hord_le
    have hsum_ge : lb ≤ ∑ a : A, n a * ((P a).natDegree : ℤ) := by
      dsimp only [lb, M]; rw [Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ ↦
        mul_le_mul_of_nonneg_right (le_trans (min_le_left _ _) (hB n hcn a)) (Nat.cast_nonneg _)
    exact le_trans hsum_ge hord_le
  finite_co_support' g := by
    classical
    cases nonempty_fintype A
    obtain ⟨B, hB⟩ := exists_coord_lower_bound φ
    let B₀ : ℤ := min B 0; let M : ℕ := ∑ a : A, (P a).natDegree
    let hi : ℤ := max g 0 - B₀ * (M : ℤ)
    have hbox_fin : (Set.univ.pi fun _ : A ↦ Set.Icc B₀ hi).Finite :=
      Set.Finite.pi fun _ ↦ Set.finite_Icc B₀ hi
    refine (hbox_fin.preimage Finsupp.equivFunOnFinite.injective.injOn).subset fun n hn ↦ ?_
    change (HahnSeries.C (φ.coeff n) * specMonomial P n).coeff g ≠ 0 at hn
    have hcn : φ.coeff n ≠ 0 := fun h0 ↦ hn (by simp [h0])
    rw [(zmod_two_eq_zero_or_one' (φ.coeff n)).resolve_left hcn, map_one, one_mul] at hn
    have hord_le := HahnSeries.order_le_of_coeff_ne_zero hn
    rw [(order_specMonomial P hP n).2] at hord_le
    intro a _
    have hlo : B₀ ≤ n a := le_trans (min_le_left _ _) (hB n hcn a)
    refine ⟨hlo, ?_⟩
    have hrest : ∑ b ∈ Finset.univ.erase a, B₀ * ((P b).natDegree : ℤ) ≤
        ∑ b ∈ Finset.univ.erase a, n b * ((P b).natDegree : ℤ) :=
      Finset.sum_le_sum fun b _ ↦
        mul_le_mul_of_nonneg_right (le_trans (min_le_left _ _) (hB n hcn b)) (Nat.cast_nonneg _)
    have hsplit : ∑ x : A, n x * ((P x).natDegree : ℤ) =
        n a * ((P a).natDegree : ℤ) + ∑ x ∈ Finset.univ.erase a, n x * ((P x).natDegree : ℤ) :=
      (Finset.add_sum_erase Finset.univ
        (fun b ↦ n b * ((P b).natDegree : ℤ)) (Finset.mem_univ a)).symm
    have hsplitB : ∑ x : A, B₀ * ((P x).natDegree : ℤ) =
        B₀ * ((P a).natDegree : ℤ) + ∑ x ∈ Finset.univ.erase a, B₀ * ((P x).natDegree : ℤ) :=
      (Finset.add_sum_erase Finset.univ
        (fun b ↦ B₀ * ((P b).natDegree : ℤ)) (Finset.mem_univ a)).symm
    have hdeg_pos : (1 : ℤ) ≤ ((P a).natDegree : ℤ) := Nat.one_le_cast.mpr (hP a)
    have hB0_le : B₀ ≤ 0 := min_le_right _ _
    have hB0_prod : B₀ * ((P a).natDegree : ℤ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hB0_le (by omega)
    have hna_le : n a ≤ (n a - B₀) * ((P a).natDegree : ℤ) + B₀ := by
      have : 0 ≤ n a - B₀ := by omega
      nlinarith
    have hsumB_eq : ∑ b : A, B₀ * ((P b).natDegree : ℤ) = B₀ * (M : ℤ) := by
      dsimp only [M]; rw [Nat.cast_sum, Finset.mul_sum]
    have hmaxg : g ≤ max g 0 := le_max_left _ _
    have ha_eq : (Finsupp.equivFunOnFinite n) a = n a := rfl
    dsimp only [hi]
    linarith

/-- Specialization ring homomorphism $\mathbb{F}_2((A)) \to \mathbb{F}_2((1/z))$ sending each
formal variable $a \in A$ to a non-constant polynomial $P(a) \in \mathbb{F}_2[z]$ embedded at
infinity via `LaurentSeries.polyAtInf`. -/
noncomputable def specializeAtInf [Finite A] (P : A → Polynomial (ZMod 2))
    (hP : ∀ a, 1 ≤ (P a).natDegree) :
    (ZMod 2)⟦A →₀ ℤ⟧ →+* LaurentSeries (ZMod 2) where
  toFun φ := (specSummableFamily P hP φ).hsum
  map_zero' := by
    have h0 : specSummableFamily P hP 0 = 0 := by ext n; simp [specSummableFamily]
    rw [h0, HahnSeries.SummableFamily.hsum_zero]
  map_one' := by
    ext k
    simp only [HahnSeries.SummableFamily.coeff_hsum, specSummableFamily,
      HahnSeries.SummableFamily.coe_mk]
    rw [finsum_eq_single _ (0 : A →₀ ℤ)]
    · simp [specMonomial_zero]
    · intro n hn; simp [HahnSeries.coeff_one, hn]
  map_add' φ ψ := by
    have hadd : specSummableFamily P hP (φ + ψ) =
        specSummableFamily P hP φ + specSummableFamily P hP ψ := by
      ext n; simp [specSummableFamily, map_add, add_mul]
    rw [hadd, HahnSeries.SummableFamily.hsum_add]
  map_mul' φ ψ := by
    rw [← HahnSeries.SummableFamily.hsum_mul]; ext k
    classical
    let S := specSummableFamily P hP φ; let T := specSummableFamily P hP ψ
    let ST := S.mul T; let W := specSummableFamily P hP (φ * ψ)
    change W.hsum.coeff k = ST.hsum.coeff k
    have hterm_eq : ∀ p q : A →₀ ℤ,
        HahnSeries.C (φ.coeff p * ψ.coeff q) * specMonomial P (p + q) =
          (HahnSeries.C (φ.coeff p) * specMonomial P p) *
            (HahnSeries.C (ψ.coeff q) * specMonomial P q) := fun p q ↦ by
      rw [map_mul, specMonomial_add P hP p q]; ring
    let Fp : Finset ((A →₀ ℤ) × (A →₀ ℤ)) :=
      (ST.finite_co_support k).toFinset ∪
        (W.finite_co_support k).toFinset.biUnion fun n ↦
          Finset.antidiagonal φ.isPWO_support ψ.isPWO_support n
    let Fn : Finset (A →₀ ℤ) :=
      (W.finite_co_support k).toFinset ∪ Fp.image fun pq ↦ pq.1 + pq.2
    have hFp_sub : ∀ pq, (ST pq).coeff k ≠ 0 → pq ∈ Fp := fun pq hpq ↦
      Finset.mem_union_left _ ((ST.finite_co_support k).mem_toFinset.mpr hpq)
    have hFn_sub : ∀ n, (W n).coeff k ≠ 0 → n ∈ Fn := fun n hn ↦
      Finset.mem_union_left _ ((W.finite_co_support k).mem_toFinset.mpr hn)
    rw [HahnSeries.SummableFamily.coeff_hsum, HahnSeries.SummableFamily.coeff_hsum,
      finsum_eq_sum_of_support_subset _ (fun n hn ↦ Finset.mem_coe.mpr (hFn_sub n hn)),
      finsum_eq_sum_of_support_subset _ (fun pq hpq ↦ Finset.mem_coe.mpr (hFp_sub pq hpq))]
    have hWn : ∀ n ∈ Fn, (W n).coeff k =
        ∑ pq ∈ Fp.filter (fun pq ↦ pq.1 + pq.2 = n), (ST pq).coeff k := by
      intro n _
      dsimp only [W, specSummableFamily, HahnSeries.SummableFamily.coe_mk]
      have hlhs : (HahnSeries.C ((φ * ψ).coeff n) * specMonomial P n).coeff k =
          ∑ x ∈ Finset.antidiagonal φ.isPWO_support ψ.isPWO_support n,
            (HahnSeries.C (φ.coeff x.1 * ψ.coeff x.2) * specMonomial P n).coeff k := by
        simp only [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
          HahnSeries.coeff_mul, Finset.sum_mul]
      rw [hlhs]
      have hstep1 : ∑ pq ∈ Fp.filter (fun pq ↦ pq.1 + pq.2 = n), (ST pq).coeff k =
          ∑ pq ∈ Fp.filter (fun pq ↦ pq.1 + pq.2 = n),
            (HahnSeries.C (φ.coeff pq.1 * ψ.coeff pq.2) * specMonomial P n).coeff k :=
        Finset.sum_congr rfl fun pq hpq ↦ by
          change (S pq.1 * T pq.2).coeff k = _
          dsimp only [S, T, specSummableFamily, HahnSeries.SummableFamily.coe_mk]
          rw [← hterm_eq, (Finset.mem_filter.mp hpq).2]
      symm
      refine hstep1.trans ?_
      apply Finset.sum_bij_ne_zero (fun pq _ _ ↦ pq)
      · intro pq hpq hne
        rw [Finset.mem_filter] at hpq; rw [Finset.mem_antidiagonal]
        refine ⟨?_, ?_, hpq.2⟩
        · intro h0; rw [h0, zero_mul, map_zero, zero_mul, HahnSeries.coeff_zero] at hne
          exact hne rfl
        · intro h0; rw [h0, mul_zero, map_zero, zero_mul, HahnSeries.coeff_zero] at hne
          exact hne rfl
      · intro _ _ _ _ _ _ h; exact h
      · intro pq hpq hne
        have hpq_anti := Finset.mem_antidiagonal.mp hpq
        refine ⟨pq, Finset.mem_filter.mpr ⟨hFp_sub pq ?_, hpq_anti.2.2⟩, hne, rfl⟩
        change (S pq.1 * T pq.2).coeff k ≠ 0
        dsimp only [S, T, specSummableFamily, HahnSeries.SummableFamily.coe_mk]
        rwa [← hterm_eq, hpq_anti.2.2]
      · intro _ _ _; rfl
    rw [Finset.sum_congr rfl hWn]
    exact Finset.sum_fiberwise_of_maps_to
      (fun pq hpq ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hpq)) _

private theorem coeff_specializeAtInf [Finite A] (P : A → Polynomial (ZMod 2))
    (hP : ∀ a, 1 ≤ (P a).natDegree) (φ : (ZMod 2)⟦A →₀ ℤ⟧) (k : ℤ) :
    (specializeAtInf P hP φ).coeff k =
      ∑ᶠ n, (HahnSeries.C (φ.coeff n) * specMonomial P n).coeff k := by
  exact HahnSeries.SummableFamily.coeff_hsum

@[simp, grind =]
theorem specializeAtInf_single [Finite A] (P : A → Polynomial (ZMod 2))
    (hP : ∀ a, 1 ≤ (P a).natDegree) (n : A →₀ ℤ) (c : ZMod 2) :
    specializeAtInf P hP (HahnSeries.single n c) =
      HahnSeries.C c * (n.prod fun a k ↦ (LaurentSeries.polyAtInf (P a)) ^ (-k)) := by
  ext k; rw [coeff_specializeAtInf, finsum_eq_single _ n]
  · simp [specMonomial]
  · intro m hm; simp [hm]

@[simp, grind =]
theorem specializeAtInf_formalVar [Finite A] (P : A → Polynomial (ZMod 2))
    (hP : ∀ a, 1 ≤ (P a).natDegree) (a : A) :
    specializeAtInf P hP (formalVar a) = LaurentSeries.polyAtInf (P a) := by
  have hneg : -Finsupp.single a (1 : ℤ) = Finsupp.single a (-1 : ℤ) := by ext b; simp
  rw [formalVar_def, specializeAtInf_single, map_one, one_mul, hneg,
    Finsupp.prod_single_index (by simp), neg_neg, zpow_one]

@[simp, grind =]
theorem specializeAtInf_invVar [Finite A] (P : A → Polynomial (ZMod 2))
    (hP : ∀ a, 1 ≤ (P a).natDegree) (a : A) :
    specializeAtInf P hP (invVar a) = (LaurentSeries.polyAtInf (P a))⁻¹ := by
  rw [invVar_def, specializeAtInf_single, map_one, one_mul,
    Finsupp.prod_single_index (by simp), zpow_neg_one]

@[simp, grind =]
theorem specializeAtInf_ofMvPolynomial [Finite A] (P : A → Polynomial (ZMod 2))
    (hP : ∀ a, 1 ≤ (P a).natDegree) (q : MvPolynomial A (ZMod 2)) :
    specializeAtInf P hP (ofMvPolynomial q) =
      LaurentSeries.polyAtInf (MvPolynomial.eval₂ Polynomial.C P q) := by
  classical
  induction q using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [ofMvPolynomial_monomial, specializeAtInf_single, MvPolynomial.eval₂_monomial, map_mul]
    congr 1
    · ext k
      rw [LaurentSeries.coeff_polyAtInf, Polynomial.coeff_C]
      by_cases hk : k = 0
      · subst hk; simp [HahnSeries.C_apply]
      · have hC : (HahnSeries.C c : LaurentSeries (ZMod 2)).coeff k = 0 := by
          rw [HahnSeries.C_apply, HahnSeries.coeff_single, ite_eq_right hk]
        rw [hC]
        by_cases hnn : k ≤ 0
        · have hne_nat : (-k).toNat ≠ 0 := by omega
          rw [ite_eq_left hnn, ite_eq_right hne_nat]
        · rw [ite_eq_right hnn]
    · cases nonempty_fintype A
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ by simp), Finsupp.prod_fintype _ _ (fun _ ↦ by simp),
        map_prod]
      exact Finset.prod_congr rfl fun a _ ↦ by simp [map_pow]
  | add q₁ q₂ hq₁ hq₂ =>
    rw [map_add (ofMvPolynomial (A := A)), RingHom.map_add, hq₁, hq₂, MvPolynomial.eval₂_add,
      map_add (LaurentSeries.polyAtInf (K := ZMod 2))]

private lemma cfNum_cfDen_congr {g₁ g₂ : ℕ → Polynomial (ZMod 2)} {n : ℕ}
    (h : ∀ k ≤ n, g₁ k = g₂ k) :
    LaurentSeries.cfNum g₁ n = LaurentSeries.cfNum g₂ n ∧
      LaurentSeries.cfDen g₁ n = LaurentSeries.cfDen g₂ n := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    cases m with
    | zero => simp [h 0 le_rfl]
    | succ m =>
      cases m with
      | zero => simp [h 0 (by omega), h 1 le_rfl]
      | succ r =>
        rcases ih (r + 1) (by omega) (fun k hk ↦ h k (by omega)) with ⟨hn1, hd1⟩
        rcases ih r (by omega) (fun k hk ↦ h k (by omega)) with ⟨hn0, hd0⟩
        rw [LaurentSeries.cfNum_add_two, LaurentSeries.cfNum_add_two,
          LaurentSeries.cfDen_add_two, LaurentSeries.cfDen_add_two,
          hn1, hd1, hn0, hd0, h (r + 2) le_rfl]
        exact ⟨rfl, rfl⟩

@[simp, grind =]
theorem specializeAtInf_cfFinite [Finite A] (P : A → Polynomial (ZMod 2))
    (hP : ∀ a, 1 ≤ (P a).natDegree) :
    ∀ {w : List A} (hw : w ≠ []),
      specializeAtInf P hP (cfFinite w) =
        LaurentSeries.cfConv (fun k ↦ P (w.getD k (w.head hw))) (w.length - 1)
  | [], hw => (hw rfl).elim
  | [a], _ => by simp [LaurentSeries.cfConv_zero]
  | a :: b :: rest, _ => by
    have htail_ne : b :: rest ≠ [] := List.cons_ne_nil b rest
    rcases isUnit_cfFinite_of_ne_nil htail_ne with ⟨u, hu⟩
    have hmap_inv : specializeAtInf P hP (Ring.inverse (cfFinite (b :: rest))) =
        (specializeAtInf P hP (cfFinite (b :: rest)))⁻¹ := by
      rw [← hu, Ring.inverse_unit]
      have hmul1 : specializeAtInf P hP (u : (ZMod 2)⟦A →₀ ℤ⟧) *
          specializeAtInf P hP ((u⁻¹ : ((ZMod 2)⟦A →₀ ℤ⟧)ˣ) : (ZMod 2)⟦A →₀ ℤ⟧) = 1 := by
        rw [← RingHom.map_mul, Units.mul_inv, RingHom.map_one]
      exact eq_inv_of_mul_eq_one_right hmul1
    rw [cfFinite_cons_cons, RingHom.map_add, specializeAtInf_formalVar, hmap_inv,
      specializeAtInf_cfFinite P hP htail_ne]
    set g : ℕ → Polynomial (ZMod 2) := fun k ↦ P ((a :: b :: rest).getD k a)
    have hagree : ∀ k ≤ rest.length, P ((b :: rest).getD k b) = g (k + 1) := fun k hk ↦ by
      have hk1 : k < (b :: rest).length := by simp; omega
      have hk2 : k + 1 < (a :: b :: rest).length := by simp; omega
      dsimp only [g]; rw [List.getD_eq_getElem _ _ hk1, List.getD_eq_getElem _ _ hk2]; rfl
    rcases cfNum_cfDen_congr hagree with ⟨hnum_eq, hden_eq⟩
    have htail_conv : LaurentSeries.cfConv (fun k ↦ P ((b :: rest).getD k b)) rest.length =
        LaurentSeries.cfConv (fun k ↦ g (k + 1)) rest.length := by
      rw [LaurentSeries.cfConv_def, LaurentSeries.cfConv_def, hnum_eq, hden_eq]
    have hp_ne : LaurentSeries.polyAtInf
        (LaurentSeries.cfNum (fun k ↦ g (k + 1)) rest.length) ≠ 0 := by
      rw [← LaurentSeries.cfDen_shift g rest.length]
      exact mt LaurentSeries.polyAtInf_eq_zero_iff.mp
        (LaurentSeries.cfDen_ne_zero (fun n _ ↦ hP _) (rest.length + 1))
    have hconv_shift : LaurentSeries.cfConv g (rest.length + 1) =
        LaurentSeries.polyAtInf (g 0) +
          (LaurentSeries.cfConv (fun k ↦ g (k + 1)) rest.length)⁻¹ := by
      rw [LaurentSeries.cfConv_def, LaurentSeries.cfConv_def, LaurentSeries.cfNum_shift,
        LaurentSeries.cfDen_shift, map_add, map_mul, add_div, mul_div_cancel_right₀ _ hp_ne,
        inv_div]
    change LaurentSeries.polyAtInf (g 0) +
        (LaurentSeries.cfConv (fun k ↦ P ((b :: rest).getD k b)) rest.length)⁻¹ =
      LaurentSeries.cfConv g (rest.length + 1)
    rw [htail_conv, hconv_shift]

@[simp, grind =]
theorem specializeAtInf_cfConv [Finite A] (P : A → Polynomial (ZMod 2))
    (hP : ∀ a, 1 ≤ (P a).natDegree) (u : ℕ → A) (n : ℕ) :
    specializeAtInf P hP (cfConv u n) = LaurentSeries.cfConv (fun k ↦ P (u k)) n := by
  have hne : (List.range (n + 1)).map u ≠ [] := by simp
  rw [cfConv_def, specializeAtInf_cfFinite P hP hne]
  have hlen : ((List.range (n + 1)).map u).length - 1 = n := by simp
  rw [hlen]
  have hcongr : ∀ k ≤ n, P (((List.range (n + 1)).map u).getD k
      (((List.range (n + 1)).map u).head hne)) = P (u k) := fun k hk ↦ by
    have hk_lt : k < ((List.range (n + 1)).map u).length := by simp; omega
    rw [List.getD_eq_getElem _ _ hk_lt, List.getElem_map, List.getElem_range]
  rcases cfNum_cfDen_congr hcongr with ⟨hnum, hden⟩
  rw [LaurentSeries.cfConv_def, LaurentSeries.cfConv_def, hnum, hden]

/-- If every nonzero multi-index of $\varphi \in \mathbb{F}_2((A))$ has coordinates $\ge B$ (with
$B \le 0$) and $\mathrm{val}(\varphi) \ge M$, then every nonzero coefficient of
`specializeAtInf P hP φ` has order at least $M + B \cdot \sum_{a \in A} \deg P(a)$. -/
theorem coeff_specializeAtInf_eq_zero_of_lt [Fintype A] (P : A → Polynomial (ZMod 2))
    (hP : ∀ a, 1 ≤ (P a).natDegree) {φ : (ZMod 2)⟦A →₀ ℤ⟧} {B M k : ℤ}
    (hB0 : B ≤ 0) (hB : ∀ n, φ.coeff n ≠ 0 → ∀ a, B ≤ n a)
    (hM : (M : WithTop ℤ) ≤ seriesVal φ)
    (hk : k < M + B * (∑ a : A, ((P a).natDegree : ℤ))) :
    (specializeAtInf P hP φ).coeff k = 0 := by
  rw [coeff_specializeAtInf]
  refine finsum_eq_zero_of_forall_eq_zero fun n ↦ ?_
  by_cases hcn : φ.coeff n = 0
  · simp [hcn]
  · rw [(zmod_two_eq_zero_or_one' (φ.coeff n)).resolve_left hcn, map_one, one_mul]
    apply HahnSeries.coeff_eq_zero_of_lt_order
    rw [(order_specMonomial P hP n).2]
    have hdeg_ge : M ≤ totalDeg n := (le_seriesVal_iff.mp hM) n hcn
    rw [totalDeg_eq_univ_sum] at hdeg_ge
    have hsum_bound : ∑ a : A, (n a - B) ≤
        ∑ a : A, (n a - B) * ((P a).natDegree : ℤ) := by
      refine Finset.sum_le_sum fun a _ ↦ ?_
      have : 0 ≤ n a - B := by have := hB n hcn a; omega
      have : (1 : ℤ) ≤ ((P a).natDegree : ℤ) := Nat.one_le_cast.mpr (hP a)
      nlinarith
    have h1 : ∑ a : A, (n a - B) = (∑ a : A, n a) - ∑ a : A, B := Finset.sum_sub_distrib _ _
    have h2 : ∑ a : A, (n a - B) * ((P a).natDegree : ℤ) =
        (∑ a : A, n a * ((P a).natDegree : ℤ)) - B * ∑ a : A, ((P a).natDegree : ℤ) := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hcard_B : ∑ _a : A, B ≤ 0 := Finset.sum_nonpos fun _ _ ↦ hB0
    linarith

/-- Along any sequence $F_k \to L$ in $\mathbb{F}_2((A))$ with a uniform coordinate lower bound
$B \in \mathbb{Z}$, the specializations `specializeAtInf P hP (F k)` converge to
`specializeAtInf P hP L` both in `LaurentSeries.infAbs 2` and in the canonical valuation topology
on `LaurentSeries (ZMod 2)`. -/
theorem tendsto_infAbs_specializeAtInf_of_bddBelow [Finite A] (P : A → Polynomial (ZMod 2))
    (hP : ∀ a, 1 ≤ (P a).natDegree) {F : ℕ → (ZMod 2)⟦A →₀ ℤ⟧} {L : (ZMod 2)⟦A →₀ ℤ⟧}
    {B : ℤ} (hB : ∀ k n, (F k).coeff n ≠ 0 → ∀ a, B ≤ n a)
    (hlim : Filter.Tendsto F Filter.atTop (nhds L)) :
    Filter.Tendsto
        (fun k ↦ LaurentSeries.infAbs 2 (specializeAtInf P hP (F k) - specializeAtInf P hP L))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ specializeAtInf P hP (F k))
        Filter.atTop (nhds (specializeAtInf P hP L)) := by
  cases nonempty_fintype A
  have hLB : ∀ n, L.coeff n ≠ 0 → ∀ a, B ≤ n a := bddBelow_of_tendsto hB hlim
  let B₀ : ℤ := min B 0; let Sdeg : ℤ := ∑ a : A, ((P a).natDegree : ℤ)
  have hdiff_zero : ∀ D : ℤ, ∃ N : ℕ, ∀ k ≥ N, ∀ m < D,
      (specializeAtInf P hP (F k) - specializeAtInf P hP L).coeff m = 0 := by
    intro D
    obtain ⟨N, hN⟩ := (tendsto_iff_seriesVal_sub_tendsto_top.mp hlim) (D - B₀ * Sdeg)
    refine ⟨N, fun k hk m hm ↦ ?_⟩
    rw [← RingHom.map_sub]
    refine coeff_specializeAtInf_eq_zero_of_lt P hP (B := B₀) (M := D - B₀ * Sdeg)
      (min_le_right _ _) (fun n hn a ↦ ?_) (hN k hk) (by dsimp only [Sdeg]; omega)
    rw [HahnSeries.coeff_sub] at hn
    by_cases hFn : (F k).coeff n = 0
    · rw [hFn, zero_sub, neg_ne_zero] at hn; exact le_trans (min_le_left _ _) (hLB n hn a)
    · exact le_trans (min_le_left _ _) (hB k n hFn a)
  refine ⟨?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2⁻¹ : ℝ) < 1)
    have hd' : (2 : ℝ) ^ (-(d : ℤ)) < ε := by simpa [zpow_neg, zpow_natCast, inv_pow] using hd
    obtain ⟨N, hN⟩ := hdiff_zero d
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (LaurentSeries.infAbs_nonneg (by norm_num : (1 : ℝ) < 2) _)]
    set δ := specializeAtInf P hP (F k) - specializeAtInf P hP L
    by_cases hδ : δ = 0
    · rw [hδ, LaurentSeries.infAbs_zero]; exact hε
    · rw [LaurentSeries.infAbs_of_ne_zero hδ]
      refine lt_of_le_of_lt ((zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr ?_) hd'
      have hord_ge : (d : ℤ) ≤ δ.order := by
        by_contra hlt
        exact hδ (HahnSeries.coeff_order_eq_zero.mp (hN k hk δ.order (not_le.mp hlt)))
      omega
  · rw [Filter.tendsto_def]; intro U hU
    obtain ⟨γ, hγ⟩ := Valued.mem_nhds.mp hU
    let e := MonoidWithZeroHom.ValueGroup₀.embedding γ.1
    have he_ne : e ≠ 0 := by simp [e]
    let D : ℤ := -(WithZero.log e - 1)
    have hD_lt : WithZero.exp (-D) < e := by
      rw [← WithZero.lt_log_iff_exp_lt he_ne]; dsimp only [D]; omega
    obtain ⟨N, hN⟩ := hdiff_zero D
    rw [Filter.mem_atTop_sets]; refine ⟨N, fun k hk ↦ hγ ?_⟩
    rw [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding]
    exact lt_of_le_of_lt
      ((LaurentSeries.valuation_le_iff_coeff_lt_eq_zero (ZMod 2)).mpr (hN k hk)) hD_lt

/-- Specialization commutes with infinite continued fractions:
$\mathrm{specializeAtInf}\, P\, hP\, (\mathrm{CF}(\mathbf{u})) =
\mathrm{cfLimit}\, (n \mapsto P(u_n))$. -/
theorem specializeAtInf_cf [Finite A] (P : A → Polynomial (ZMod 2))
    (hP : ∀ a, 1 ≤ (P a).natDegree) (u : ℕ → A) :
    specializeAtInf P hP (cf u) = LaurentSeries.cfLimit (fun n ↦ P (u n)) := by
  have hB : ∀ k n, (cfConv u k).coeff n ≠ 0 → ∀ a, (-1 : ℤ) ≤ n a := by
    intro k n hn a
    have hdecomp : cfConv u k = formalVar (u 0) + (cfConv u k - formalVar (u 0)) := by ring
    rw [hdecomp, HahnSeries.coeff_add] at hn
    by_cases h1 : (formalVar (u 0)).coeff n = 0
    · rw [h1, zero_add] at hn
      have hrange : (List.range (k + 1)).map u =
          u 0 :: (List.range k).map (fun j ↦ u (j + 1)) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
      have hmem : cfConv u k - formalVar (u 0) ∈ Set.range (ofMvPowerSeries (A := A)) := by
        rw [cfConv_def, hrange]; exact cfFinite_sub_formalVar_mem_range_ofMvPowerSeries _ _
      have := (mem_range_ofMvPowerSeries_iff.mp hmem) n hn a; omega
    · rw [formalVar_def, HahnSeries.coeff_single] at h1
      split_ifs at h1 with heq
      · subst heq
        by_cases hau : a = u 0
        · subst hau; simp
        · have hneg : (-Finsupp.single (u 0) (1 : ℤ)) a = 0 := by
            classical rw [Finsupp.neg_apply, Finsupp.single_apply, ite_eq_right (Ne.symm hau),
              neg_zero]
          change -1 ≤ (-Finsupp.single (u 0) (1 : ℤ)) a; omega
      · exact (h1 rfl).elim
  have hlim_abs := (tendsto_infAbs_specializeAtInf_of_bddBelow P hP hB (tendsto_cfConv u)).1
  simp only [specializeAtInf_cfConv] at hlim_abs
  apply LaurentSeries.cfLimit_unique (fun n _ ↦ hP (u n))
  intro n m hm
  let E : ℤ := ((LaurentSeries.cfDen (fun j ↦ P (u j)) n).natDegree : ℤ) +
    ((LaurentSeries.cfDen (fun j ↦ P (u j)) (n + 1)).natDegree : ℤ)
  rw [Metric.tendsto_atTop] at hlim_abs
  obtain ⟨N, hN⟩ := hlim_abs ((2 : ℝ) ^ (-E)) (by positivity)
  let K := max (n + 1) N
  have hsmall : LaurentSeries.infAbs 2
      (LaurentSeries.cfConv (fun j ↦ P (u j)) K - specializeAtInf P hP (cf u)) <
      (2 : ℝ) ^ (-E) := by
    have hraw := hN K (le_max_right _ _)
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (LaurentSeries.infAbs_nonneg (by norm_num : (1 : ℝ) < 2) _)] at hraw
  have hcoeff_K : (LaurentSeries.cfConv (fun j ↦ P (u j)) K).coeff m =
      (specializeAtInf P hP (cf u)).coeff m := by
    set δ := LaurentSeries.cfConv (fun j ↦ P (u j)) K - specializeAtInf P hP (cf u)
    have hδ0 : δ.coeff m = 0 := by
      by_cases hδ : δ = 0
      · simp [hδ]
      · rw [LaurentSeries.infAbs_of_ne_zero hδ,
          zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)] at hsmall
        exact HahnSeries.coeff_eq_zero_of_lt_order (by dsimp only [E] at hsmall; omega)
    rwa [HahnSeries.coeff_sub, sub_eq_zero] at hδ0
  have hmono_deg : ∀ {i j : ℕ}, i ≤ j →
      (LaurentSeries.cfDen (fun r ↦ P (u r)) i).natDegree ≤
        (LaurentSeries.cfDen (fun r ↦ P (u r)) j).natDegree := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ r _ ih =>
      exact le_trans ih (le_of_lt
        (LaurentSeries.natDegree_cfDen_strictMono (fun t _ ↦ hP (u t)) (by omega)))
  have hm_ltK : m < ((LaurentSeries.cfDen (fun j ↦ P (u j)) K).natDegree : ℤ) +
      ((LaurentSeries.cfDen (fun j ↦ P (u j)) (K + 1)).natDegree : ℤ) := by
    have h1 := hmono_deg (le_trans (Nat.le_succ n) (le_max_left (n + 1) N))
    have h2 := hmono_deg (Nat.succ_le_succ (le_trans (Nat.le_succ n) (le_max_left (n + 1) N)))
    have h1' : ((LaurentSeries.cfDen (fun j ↦ P (u j)) n).natDegree : ℤ) ≤
        ((LaurentSeries.cfDen (fun j ↦ P (u j)) K).natDegree : ℤ) := Int.ofNat_le.mpr h1
    have h2' : ((LaurentSeries.cfDen (fun j ↦ P (u j)) (n + 1)).natDegree : ℤ) ≤
        ((LaurentSeries.cfDen (fun j ↦ P (u j)) (K + 1)).natDegree : ℤ) := Int.ofNat_le.mpr h2
    omega
  have hK_lim := LaurentSeries.coeff_cfLimit_eq_coeff_cfConv
    (a := fun j ↦ P (u j)) (fun j _ ↦ hP (u j)) K hm_ltK
  have hn_lim := LaurentSeries.coeff_cfLimit_eq_coeff_cfConv
    (a := fun j ↦ P (u j)) (fun j _ ↦ hP (u j)) n hm
  rw [← hcoeff_K, ← hK_lim, hn_lim]

/-- When all specializing polynomials $P(a)$ share a common positive degree $d \ge 1$, the
specialization map `specializeAtInf P hP` is globally continuous on $\mathbb{F}_2((A))$. -/
theorem continuous_specializeAtInf_of_natDegree_eq [Finite A] (P : A → Polynomial (ZMod 2))
    (hP : ∀ a, 1 ≤ (P a).natDegree) {d : ℕ} (hd : ∀ a, (P a).natDegree = d) :
    Continuous (specializeAtInf P hP) := by
  cases nonempty_fintype A
  refine continuous_of_continuousAt_zero (specializeAtInf P hP).toAddMonoidHom ?_
  rw [ContinuousAt, map_zero, Filter.tendsto_def]; intro U hU
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp hU
  let e := MonoidWithZeroHom.ValueGroup₀.embedding γ.1
  have he_ne : e ≠ 0 := by simp [e]
  let D : ℤ := -(WithZero.log e - 1)
  have hD_lt : WithZero.exp (-D) < e := by
    rw [← WithZero.lt_log_iff_exp_lt he_ne]; dsimp only [D]; omega
  let D₀ : ℤ := max D 0
  rw [Metric.mem_nhds_iff]
  refine ⟨(2 : ℝ) ^ (-D₀), by positivity, fun φ hφ ↦ hγ ?_⟩
  rw [Metric.mem_ball, dist_mvLaurent_def, sub_zero, seriesNorm_lt_zpow_iff] at hφ
  rw [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding]
  refine lt_of_le_of_lt
    ((LaurentSeries.valuation_le_iff_coeff_lt_eq_zero (ZMod 2)).mpr fun k hk ↦ ?_) hD_lt
  change (specializeAtInf P hP φ).coeff k = 0
  rw [coeff_specializeAtInf]
  refine finsum_eq_zero_of_forall_eq_zero fun n ↦ ?_
  by_cases hcn : φ.coeff n = 0
  · simp [hcn]
  · rw [(zmod_two_eq_zero_or_one' (φ.coeff n)).resolve_left hcn, map_one, one_mul]
    apply HahnSeries.coeff_eq_zero_of_lt_order
    rw [(order_specMonomial P hP n).2]
    have hdeg_ge : D₀ + 1 ≤ totalDeg n := (le_seriesVal_iff.mp hφ) n hcn
    have hord_eq : ∑ a : A, n a * ((P a).natDegree : ℤ) = totalDeg n * (d : ℤ) := by
      simp only [hd, totalDeg_eq_univ_sum, Finset.sum_mul]
    rw [hord_eq]
    by_cases hA : Nonempty A
    · obtain ⟨a₀⟩ := hA
      have hd1 : (1 : ℤ) ≤ (d : ℤ) := Nat.one_le_cast.mpr (hd a₀ ▸ hP a₀)
      have := le_max_right D 0; have := le_max_left D 0; nlinarith
    · have hn0 : n = 0 := Finsupp.ext fun a ↦ (hA ⟨a⟩).elim
      subst hn0; rw [totalDeg_zero] at hdeg_ge
      have := le_max_right D 0; omega

/-- Counterexample to unrestricted global continuity of `specializeAtInf` when two letters are sent
to non-constant polynomials of distinct positive degrees ($a_0 \mapsto z$ and $a_1 \mapsto z^2$ on
$A = \mathrm{Fin}\, 2$): the monomials $\varphi_m = a_0^{-2m} a_1^m$ converge to $0$ in
$\mathbb{F}_2((A))$ ($\mathrm{val}(\varphi_m) = m$), whereas every $\varphi_m$ specializes to
$1 \in \mathbb{F}_2((1/z))$. -/
theorem not_continuous_specializeAtInf_counterexample :
    let P : Fin 2 → Polynomial (ZMod 2) := ![Polynomial.X, Polynomial.X ^ 2]
    ∃ hP : ∀ a : Fin 2, 1 ≤ (P a).natDegree,
      (∃ φ : ℕ → (ZMod 2)⟦Fin 2 →₀ ℤ⟧,
        Filter.Tendsto φ Filter.atTop (nhds 0) ∧
        ∀ m, specializeAtInf P hP (φ m) = 1) ∧
      ¬ Continuous (specializeAtInf P hP) := by
  intro P
  have hP : ∀ a : Fin 2, 1 ≤ (P a).natDegree := fun a ↦ by fin_cases a <;> simp [P]
  let φ : ℕ → (ZMod 2)⟦Fin 2 →₀ ℤ⟧ :=
    fun m ↦ (invVar (0 : Fin 2)) ^ (2 * m) * (formalVar (1 : Fin 2)) ^ m
  have hφ_lim : Filter.Tendsto φ Filter.atTop (nhds 0) := by
    rw [tendsto_iff_seriesVal_sub_tendsto_top]; intro M
    refine ⟨M.toNat, fun m hm ↦ ?_⟩
    rw [sub_zero]; dsimp only [φ]
    rw [seriesVal_mul, seriesVal_pow, seriesVal_pow, seriesVal_invVar]
    have hfv : seriesVal (formalVar (1 : Fin 2)) = ((-1 : ℤ) : WithTop ℤ) :=
      seriesVal_formalVar (1 : Fin 2)
    rw [hfv]
    have h1 : (2 * m) • (1 : WithTop ℤ) = ((2 * (m : ℤ) : ℤ) : WithTop ℤ) := by
      rw [nsmul_one, ← WithTop.coe_natCast, Nat.cast_mul, Nat.cast_ofNat]
    have h2 : m • ((-1 : ℤ) : WithTop ℤ) = ((-(m : ℤ) : ℤ) : WithTop ℤ) := by
      rw [← WithTop.coe_nsmul]; congr 1; simp
    rw [h1, h2, ← WithTop.coe_add, WithTop.coe_le_coe]; omega
  have hφ_spec : ∀ m, specializeAtInf P hP (φ m) = 1 := fun m ↦ by
    dsimp only [φ]
    rw [map_mul, map_pow, map_pow, specializeAtInf_invVar, specializeAtInf_formalVar]
    have h0 : P 0 = Polynomial.X := rfl
    have h1 : P 1 = Polynomial.X ^ 2 := rfl
    rw [h0, h1, map_pow]
    have hX_ne : LaurentSeries.polyAtInf (Polynomial.X : Polynomial (ZMod 2)) ≠ 0 :=
      mt LaurentSeries.polyAtInf_eq_zero_iff.mp Polynomial.X_ne_zero
    rw [pow_mul, inv_pow, ← mul_pow, inv_mul_cancel₀ (pow_ne_zero 2 hX_ne), one_pow]
  refine ⟨hP, ⟨φ, hφ_lim, hφ_spec⟩, fun hcont ↦ ?_⟩
  have hlim1 : Filter.Tendsto (fun m ↦ specializeAtInf P hP (φ m)) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, map_zero] using (hcont.tendsto 0).comp hφ_lim
  have hlim2 : Filter.Tendsto (fun m ↦ specializeAtInf P hP (φ m)) Filter.atTop (nhds 1) := by
    simpa only [hφ_spec] using (tendsto_const_nhds (x := (1 : LaurentSeries (ZMod 2))))
  exact one_ne_zero (tendsto_nhds_unique hlim2 hlim1)

end Specialization

end Papers.arxiv_2301_09958
