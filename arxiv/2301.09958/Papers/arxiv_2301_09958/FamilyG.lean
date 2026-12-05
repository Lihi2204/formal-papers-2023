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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Periodic
public import Mathlib.Order.Interval.Finset.Defs
public import Papers.arxiv_2301_09958.AlgebraicDegree
public import Papers.arxiv_2301_09958.FamilyGMatrix
public import Papers.arxiv_2301_09958.FamilyGRenorm
public import Papers.arxiv_2301_09958.LaurentSeriesCF
public import Papers.arxiv_2301_09958.MvLaurentSeries
public import Papers.arxiv_2301_09958.WordFamilies

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The Automatic Family $\mathcal{G}$ and Algebraicity of Its Continued Fractions

This module formalizes Subsection 3.2 (analytic convergence and Frobenius equations), Theorem 1.2
(`\label{thm:pd2sum}`), and Corollary 1.3 (`\label{thm:coro}`) of Yining Hu, *Algebraic automatic
continued fractions in characteristic $2$ II* (`arXiv:2301.09958v1`), in Lean with standard
axioms.

## Main declarations

- `Papers.«arxiv-2301.09958».cfMat_seqG_one_add_mul_period`: bridge identifying the convergent
  matrix of $\mathcal{G}(u_0, v_0, \Upsilon')$ at prefix length $|u_{1+qk}|$ with the matrix
  iterate $m_{1s^q}$ built from $m_0 = \mathrm{wordInvMat}(u_0)$ and
  $w_0 = \mathrm{wordInvMat}(v_0)$.
- `Papers.«arxiv-2301.09958».exists_tendsto_bigL_g`,
  `Papers.«arxiv-2301.09958».summable_gSeriesTerm`,
  `Papers.«arxiv-2301.09958».exists_tendsto_matM_replicate` (Lemma 3.5): convergence of
  $(L_i)_i$ to a valuation-$0$ unit $f$ satisfying $f^{2^k} l = f$, summability of
  $H_j = \sum_{q=0}^\infty c_j^{(q)} / L_q$, and convergence of $m_{1s^q}$ to
  $f \cdot (m_1 + \sum_{j=1}^k H_j)$.
- `Papers.«arxiv-2301.09958».isAlgebraic_cf_seqG` and
  `Papers.«arxiv-2301.09958».isAlgebraic_cf_of_mem_familyG_even`: Theorem 1.2
  (`\label{thm:pd2sum}`), proving $\mathrm{CF}(\mathcal{G}(u_0, v_0, \Upsilon))$ is algebraic
  over $\mathbb{F}_2(A)$ of degree at most $2^k$ when $\Upsilon$ is $k$-periodic with an even
  number of $1$'s per period.
- `Papers.«arxiv-2301.09958».isAlgebraic_cf_iterate_sigmaSeq_seqP`,
  `Papers.«arxiv-2301.09958».isAlgebraic_cf_map_iterate_sigmaSeq_seqP`,
  `Papers.«arxiv-2301.09958».isAlgebraic_cf_iterate_sigmaSeq_seqP_of_eventuallyPeriodic`, and
  `Papers.«arxiv-2301.09958».isAlgebraic_cf_iterate_sigmaSeq_of_mem_familyP`: Corollary 1.3
  (`\label{thm:coro}`), proving $\mathrm{CF}(\sigma^k(\mathbf{u}))$ is algebraic over
  $\mathbb{F}_2(\mathbb{F}_2)$ (and any finite alphabet embedding) of degree at most $2^n$ for
  all $k \ge 1$ and binary $\mathbf{u} \in \mathcal{P}$.

## Source correspondence

In `article3.tex` (`arXiv:2301.09958v1`):

- Subsection 3.2 (lines 926–980): convergent-matrix specialization
  (`cfMat_seqG_one_add_mul_period`), valuation facts (lines 959–967), Lemma 3.5
  (`exists_tendsto_matM_replicate`).
- Subsection 1.2 Theorem 1.2 (`\label{thm:pd2sum}`, lines 268–273) and Proof of Theorem 1.2
  (lines 981–1022): `isAlgebraic_cf_seqG` and `isAlgebraic_cf_of_mem_familyG_even`.
- Subsection 1.2 Corollary 1.3 (`\label{thm:coro}`, lines 275–281), Remark 1.1 (lines 282–286),
  and Subsection 3.3 (lines 1090–1094): `isAlgebraic_cf_iterate_sigmaSeq_seqP`,
  `isAlgebraic_cf_map_iterate_sigmaSeq_seqP`, and `isAlgebraic_cf_iterate_sigmaSeq_of_mem_familyP`.
-/

public section

namespace Papers.arxiv_2301_09958

open scoped HahnSeries Matrix Polynomial

section WordBridge

private lemma wordInvMat_wordGPairList_cons_true {A : Type*} (u₀ v₀ : List A) (s : List Bool) :
    wordInvMat (wordGPairList u₀ v₀ (true :: s)).1 =
        matM (wordInvMat u₀) (wordInvMat v₀) s ∧
      wordInvMat (wordGPairList u₀ v₀ (true :: s)).2 =
        matW (wordInvMat u₀) (wordInvMat v₀) s := by
  induction s using List.reverseRecOn with
  | nil =>
    rw [wordGPairList_cons_true, wordGPairList_nil, matM_nil, matW_nil, matM₁_def, matW₁_def,
      wordInvMat_append, wordInvMat_append]
    exact ⟨rfl, rfl⟩
  | append_singleton t b ih =>
    rcases ih with ⟨ihM, ihW⟩
    have hcons : true :: (t ++ [b]) = (true :: t) ++ [b] := rfl
    rw [hcons, wordGPairList_append]
    set p := wordGPairList u₀ v₀ (true :: t)
    cases b
    · rw [wordGPairList_cons_false, wordGPairList_nil, wordInvMat_append, wordInvMat_append,
        ihM, ihW, matM_concat_false, matW_concat_false]
      exact ⟨rfl, rfl⟩
    · rw [wordGPairList_cons_true, wordGPairList_nil, wordInvMat_append, wordInvMat_append,
        ihM, ihW, matM_concat_true, matW_concat_true]
      exact ⟨rfl, rfl⟩

/-- Along steps `1 + q * k`, the continued-fraction convergent matrix of
`seqG u₀ v₀ Υ' hu₀ hv₀` (where `Υ' 0 = true` and `Function.Periodic Υ' k`) agrees with
`matM (wordInvMat u₀) (wordInvMat v₀) (List.replicate q s).flatten`, where
`s = (List.range k).map (fun j ↦ Υ' (j + 1))`. -/
theorem cfMat_seqG_one_add_mul_period {A : Type*} {u₀ v₀ : List A} (hu₀ : u₀ ≠ [])
    (hv₀ : v₀ ≠ []) {Υ' : ℕ → Bool} {k : ℕ} (h0 : Υ' 0 = true)
    (hper : Function.Periodic Υ' k) (q : ℕ) :
    cfMat (seqG u₀ v₀ Υ' hu₀ hv₀) ((wordGU u₀ v₀ Υ' (1 + q * k)).length - 1) =
      matM (wordInvMat u₀) (wordInvMat v₀)
        (List.replicate q ((List.range k).map (fun j ↦ Υ' (j + 1)))).flatten := by
  have hpos : 1 ≤ (wordGU u₀ v₀ Υ' (1 + q * k)).length :=
    List.length_pos_iff.mpr (wordGU_ne_nil Υ' hu₀ hv₀ (1 + q * k))
  rw [cfMat_def, Nat.sub_add_cancel hpos, map_range_seqG,
    wordGU_one_add_mul_period u₀ v₀ h0 hper q]
  exact (wordInvMat_wordGPairList_cons_true u₀ v₀ _).1

end WordBridge

section BaseValuations

private lemma add_pow_two_pow' {R : Type*} [CommRing R] [CharP R 2] (a b : R) (m : ℕ) :
    (a + b) ^ (2 ^ m) = a ^ (2 ^ m) + b ^ (2 ^ m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', mul_comm 2, pow_mul, pow_mul, pow_mul, ih, CharTwo.add_sq]

private lemma mem_range_powSeries_add {A : Type*} [Finite A] {x y : (ZMod 2)⟦A →₀ ℤ⟧}
    (hx : x ∈ Set.range (ofMvPowerSeries (A := A)))
    (hy : y ∈ Set.range (ofMvPowerSeries (A := A))) :
    x + y ∈ Set.range (ofMvPowerSeries (A := A)) := by
  rcases hx with ⟨fx, rfl⟩; rcases hy with ⟨fy, rfl⟩
  exact ⟨fx + fy, map_add _ fx fy⟩

private lemma mem_range_powSeries_mul {A : Type*} [Finite A] {x y : (ZMod 2)⟦A →₀ ℤ⟧}
    (hx : x ∈ Set.range (ofMvPowerSeries (A := A)))
    (hy : y ∈ Set.range (ofMvPowerSeries (A := A))) :
    x * y ∈ Set.range (ofMvPowerSeries (A := A)) := by
  rcases hx with ⟨fx, rfl⟩; rcases hy with ⟨fy, rfl⟩
  exact ⟨fx * fy, map_mul _ fx fy⟩

private lemma mem_range_powSeries_pow {A : Type*} [Finite A] {x : (ZMod 2)⟦A →₀ ℤ⟧}
    (hx : x ∈ Set.range (ofMvPowerSeries (A := A))) (n : ℕ) :
    x ^ n ∈ Set.range (ofMvPowerSeries (A := A)) := by
  rcases hx with ⟨fx, rfl⟩; exact ⟨fx ^ n, map_pow _ fx n⟩

private lemma mem_range_powSeries_matMul {A : Type*} [Finite A]
    {M N : Matrix (Fin 2) (Fin 2) ((ZMod 2)⟦A →₀ ℤ⟧)}
    (hM : ∀ i j, M i j ∈ Set.range (ofMvPowerSeries (A := A)))
    (hN : ∀ i j, N i j ∈ Set.range (ofMvPowerSeries (A := A))) :
    ∀ i j, (M * N) i j ∈ Set.range (ofMvPowerSeries (A := A)) := fun i j ↦ by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  exact mem_range_powSeries_add
    (mem_range_powSeries_mul (hM i 0) (hN 0 j))
    (mem_range_powSeries_mul (hM i 1) (hN 1 j))

private lemma mem_range_powSeries_matPow {A : Type*} [Finite A]
    {M : Matrix (Fin 2) (Fin 2) ((ZMod 2)⟦A →₀ ℤ⟧)}
    (hM : ∀ i j, M i j ∈ Set.range (ofMvPowerSeries (A := A))) (n : ℕ) :
    ∀ i j, (M ^ n) i j ∈ Set.range (ofMvPowerSeries (A := A)) := by
  induction n with
  | zero =>
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [pow_zero] <;>
      [exact ⟨1, map_one _⟩; exact ⟨0, map_zero _⟩; exact ⟨0, map_zero _⟩; exact ⟨1, map_one _⟩]
  | succ n ih => rw [pow_succ]; exact mem_range_powSeries_matMul ih hM

private lemma le_seriesVal_tsum {A : Type*} {g : ℕ → (ZMod 2)⟦A →₀ ℤ⟧} {M : ℤ}
    (hg : Summable g) (hM : ∀ q, (M : WithTop ℤ) ≤ seriesVal (g q)) :
    (M : WithTop ℤ) ≤ seriesVal (∑' q, g q) := by
  by_cases h0 : (∑' q, g q) = 0
  · rw [h0, seriesVal_zero]; exact le_top
  · obtain ⟨n, hn, hdeg⟩ := exists_coeff_ne_zero_of_ne_zero h0
    have hlim := hg.hasSum.tendsto_sum_nat
    obtain ⟨N, hN⟩ := (tendsto_iff_seriesVal_sub_tendsto_top.mp hlim) (totalDeg n + 1)
    have hdiff : ((∑ q ∈ Finset.range N, g q) - ∑' q, g q).coeff n = 0 :=
      coeff_eq_zero_of_totalDeg_lt_seriesVal
        (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) (hN N le_rfl))
    rw [HahnSeries.coeff_sub, sub_eq_zero] at hdiff
    have hsum_ne : (∑ q ∈ Finset.range N, g q).coeff n ≠ 0 := hdiff.symm ▸ hn
    have hfin : (M : WithTop ℤ) ≤ seriesVal (∑ q ∈ Finset.range N, g q) := by
      clear hdiff hsum_ne hN hlim hn hdeg h0
      induction N with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        exact le_trans (le_min ih (hM k)) (min_seriesVal_le_seriesVal_add _ _)
    exact le_trans hfin (hdeg ▸ seriesVal_le_totalDeg_of_coeff_ne_zero hsum_ne)

private lemma le_seriesVal_finsetSum {A : Type*} {ι : Type*} (T : Finset ι)
    {g : ι → (ZMod 2)⟦A →₀ ℤ⟧} {M : ℤ} (hM : ∀ i ∈ T, (M : WithTop ℤ) ≤ seriesVal (g i)) :
    (M : WithTop ℤ) ≤ seriesVal (∑ i ∈ T, g i) := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (le_min (hM a (Finset.mem_insert_self a T))
      (ih fun i hi ↦ hM i (Finset.mem_insert_of_mem hi)))
      (min_seriesVal_le_seriesVal_add _ _)

private lemma base_mat_props {A : Type*} [Finite A] {u₀ v₀ : List A} (hu₀ : u₀ ≠ [])
    (hv₀ : v₀ ≠ []) :
    let m₀ := wordInvMat u₀
    let w₀ := wordInvMat v₀
    (∀ i j, matM₁ m₀ w₀ i j ∈ Set.range (ofMvPowerSeries (A := A))) ∧
      seriesVal (matM₁ m₀ w₀ 0 0) = 0 ∧
      (∀ i j, (i, j) ≠ ((0 : Fin 2), (0 : Fin 2)) →
        (1 : WithTop ℤ) ≤ seriesVal (matM₁ m₀ w₀ i j)) ∧
      (∀ i j, matW₁ m₀ w₀ i j ∈ Set.range (ofMvPowerSeries (A := A))) ∧
      seriesVal (matW₁ m₀ w₀ 0 0) = 0 ∧
      (∀ i j, (i, j) ≠ ((0 : Fin 2), (0 : Fin 2)) →
        (1 : WithTop ℤ) ≤ seriesVal (matW₁ m₀ w₀ i j)) := by
  have hm1 : matM₁ (wordInvMat u₀) (wordInvMat v₀) = wordInvMat (u₀ ++ v₀) := by
    rw [matM₁_def, wordInvMat_append]
  have hw1 : matW₁ (wordInvMat u₀) (wordInvMat v₀) = wordInvMat (v₀ ++ u₀) := by
    rw [matW₁_def, wordInvMat_append]
  have huv : u₀ ++ v₀ ≠ [] := List.append_ne_nil_of_left_ne_nil hu₀ _
  have hvu : v₀ ++ u₀ ≠ [] := List.append_ne_nil_of_left_ne_nil hv₀ _
  have pm := wordInvMat_entries_mem_and_seriesVal (u₀ ++ v₀)
  have pw := wordInvMat_entries_mem_and_seriesVal (v₀ ++ u₀)
  rw [← hm1] at pm
  rw [← hw1] at pw
  exact ⟨pm.1, pm.2.1, pm.2.2.2 huv, pw.1, pw.2.1, pw.2.2.2 hvu⟩

private lemma base_scalars_props {A : Type*} [Finite A] {u₀ v₀ : List A} (hu₀ : u₀ ≠ [])
    (hv₀ : v₀ ≠ []) :
    let m₀ := wordInvMat u₀
    let w₀ := wordInvMat v₀
    traceR m₀ w₀ ∈ Set.range (ofMvPowerSeries (A := A)) ∧
      seriesVal (traceR m₀ w₀) = 0 ∧
      IsUnit (traceR m₀ w₀) ∧
      Ring.inverse (traceR m₀ w₀) ∈ Set.range (ofMvPowerSeries (A := A)) ∧
      seriesVal (Ring.inverse (traceR m₀ w₀)) = 0 ∧
      (∀ i j, coMat m₀ w₀ i j ∈ Set.range (ofMvPowerSeries (A := A))) ∧
      seriesVal (coMat m₀ w₀ 0 0) = 0 ∧
      seriesVal (coMat m₀ w₀ 1 1) = 0 ∧
      (1 : WithTop ℤ) ≤ seriesVal (coMat m₀ w₀ 0 1) ∧
      (1 : WithTop ℤ) ≤ seriesVal (coMat m₀ w₀ 1 0) ∧
      (coMat m₀ w₀).det ∈ Set.range (ofMvPowerSeries (A := A)) ∧
      seriesVal (coMat m₀ w₀).det = 0 ∧
      IsUnit (coMat m₀ w₀).det ∧
      Ring.inverse (coMat m₀ w₀).det ∈ Set.range (ofMvPowerSeries (A := A)) ∧
      seriesVal (Ring.inverse (coMat m₀ w₀).det) = 0 ∧
      detD m₀ w₀ ∈ Set.range (ofMvPowerSeries (A := A)) ∧
      IsUnit (detD m₀ w₀) ∧
      (4 : WithTop ℤ) ≤ seriesVal (detD m₀ w₀) ∧
      (∀ i j, coInv m₀ w₀ i j ∈ Set.range (ofMvPowerSeries (A := A))) := by
  dsimp only
  set m₀ := wordInvMat u₀
  set w₀ := wordInvMat v₀
  obtain ⟨hm_mem, hm00, hm_off, hw_mem, hw00, hw_off⟩ := base_mat_props hu₀ hv₀
  have hr_mem : traceR m₀ w₀ ∈ Set.range (ofMvPowerSeries (A := A)) := by
    simp only [traceR_def, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    exact mem_range_powSeries_add (hm_mem 0 0) (hm_mem 1 1)
  have hm11 : (1 : WithTop ℤ) ≤ seriesVal (matM₁ m₀ w₀ 1 1) := hm_off 1 1 (by decide)
  have hlt_r : seriesVal (matM₁ m₀ w₀ 0 0) < seriesVal (matM₁ m₀ w₀ 1 1) := by
    rw [hm00]; exact lt_of_lt_of_le (by decide : (0 : WithTop ℤ) < 1) hm11
  have hr_val : seriesVal (traceR m₀ w₀) = 0 := by
    simp only [traceR_def, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    rw [seriesVal_add_eq_min_of_ne (ne_of_lt hlt_r), min_eq_left hlt_r.le, hm00]
  obtain ⟨hr_u, hr_inv_mem, hr_inv_val, _⟩ :=
    isUnit_and_seriesVal_of_mem_range_ofMvPowerSeries hr_mem hr_val
  have hco_mem : ∀ i j, coMat m₀ w₀ i j ∈ Set.range (ofMvPowerSeries (A := A)) := fun i j ↦ by
    rw [coMat_def]
    refine mem_range_powSeries_add (mem_range_powSeries_add (hm_mem i j) (hw_mem i j)) ?_
    by_cases hij : i = j
    · subst hij
      have hdiag : Matrix.scalar (Fin 2) (traceR m₀ w₀) i i = traceR m₀ w₀ := by
        simp [Matrix.scalar_apply]
      rw [hdiag]; exact hr_mem
    · have hoff : Matrix.scalar (Fin 2) (traceR m₀ w₀) i j = 0 := by
        simp [Matrix.scalar_apply, hij]
      rw [hoff]; exact ⟨0, map_zero _⟩
  have hco00_eq : coMat m₀ w₀ 0 0 = matW₁ m₀ w₀ 0 0 + matM₁ m₀ w₀ 1 1 := by
    simp only [coMat_def, traceR_def, Matrix.add_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply_eq, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    calc (matM₁ m₀ w₀ 0 0 + matW₁ m₀ w₀ 0 0) + (matM₁ m₀ w₀ 0 0 + matM₁ m₀ w₀ 1 1)
        = (matM₁ m₀ w₀ 0 0 + matM₁ m₀ w₀ 0 0) + (matW₁ m₀ w₀ 0 0 + matM₁ m₀ w₀ 1 1) := by ring
      _ = matW₁ m₀ w₀ 0 0 + matM₁ m₀ w₀ 1 1 := by rw [CharTwo.add_self_eq_zero, zero_add]
  have hco11_eq : coMat m₀ w₀ 1 1 = matM₁ m₀ w₀ 0 0 + matW₁ m₀ w₀ 1 1 := by
    simp only [coMat_def, traceR_def, Matrix.add_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply_eq, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    calc (matM₁ m₀ w₀ 1 1 + matW₁ m₀ w₀ 1 1) + (matM₁ m₀ w₀ 0 0 + matM₁ m₀ w₀ 1 1)
        = (matM₁ m₀ w₀ 1 1 + matM₁ m₀ w₀ 1 1) + (matM₁ m₀ w₀ 0 0 + matW₁ m₀ w₀ 1 1) := by ring
      _ = matM₁ m₀ w₀ 0 0 + matW₁ m₀ w₀ 1 1 := by rw [CharTwo.add_self_eq_zero, zero_add]
  have hw11 : (1 : WithTop ℤ) ≤ seriesVal (matW₁ m₀ w₀ 1 1) := hw_off 1 1 (by decide)
  have hco00_val : seriesVal (coMat m₀ w₀ 0 0) = 0 := by
    have hlt : seriesVal (matW₁ m₀ w₀ 0 0) < seriesVal (matM₁ m₀ w₀ 1 1) := by
      rw [hw00]; exact lt_of_lt_of_le (by decide : (0 : WithTop ℤ) < 1) hm11
    rw [hco00_eq, seriesVal_add_eq_min_of_ne (ne_of_lt hlt), min_eq_left hlt.le, hw00]
  have hco11_val : seriesVal (coMat m₀ w₀ 1 1) = 0 := by
    have hlt : seriesVal (matM₁ m₀ w₀ 0 0) < seriesVal (matW₁ m₀ w₀ 1 1) := by
      rw [hm00]; exact lt_of_lt_of_le (by decide : (0 : WithTop ℤ) < 1) hw11
    rw [hco11_eq, seriesVal_add_eq_min_of_ne (ne_of_lt hlt), min_eq_left hlt.le, hm00]
  have hco01_val : (1 : WithTop ℤ) ≤ seriesVal (coMat m₀ w₀ 0 1) := by
    have heq : coMat m₀ w₀ 0 1 = matM₁ m₀ w₀ 0 1 + matW₁ m₀ w₀ 0 1 := by
      simp [coMat_def, Matrix.scalar_apply]
    rw [heq]
    exact le_trans (le_min (hm_off 0 1 (by decide)) (hw_off 0 1 (by decide)))
      (min_seriesVal_le_seriesVal_add _ _)
  have hco10_val : (1 : WithTop ℤ) ≤ seriesVal (coMat m₀ w₀ 1 0) := by
    have heq : coMat m₀ w₀ 1 0 = matM₁ m₀ w₀ 1 0 + matW₁ m₀ w₀ 1 0 := by
      simp [coMat_def, Matrix.scalar_apply]
    rw [heq]
    exact le_trans (le_min (hm_off 1 0 (by decide)) (hw_off 1 0 (by decide)))
      (min_seriesVal_le_seriesVal_add _ _)
  have hdetco_mem : (coMat m₀ w₀).det ∈ Set.range (ofMvPowerSeries (A := A)) := by
    rw [Matrix.det_fin_two, CharTwo.sub_eq_add]
    exact mem_range_powSeries_add
      (mem_range_powSeries_mul (hco_mem 0 0) (hco_mem 1 1))
      (mem_range_powSeries_mul (hco_mem 0 1) (hco_mem 1 0))
  have hdetco_val : seriesVal (coMat m₀ w₀).det = 0 := by
    rw [Matrix.det_fin_two, CharTwo.sub_eq_add]
    have h0011 : seriesVal (coMat m₀ w₀ 0 0 * coMat m₀ w₀ 1 1) = 0 := by
      rw [seriesVal_mul, hco00_val, hco11_val, add_zero]
    have h0110 : (2 : WithTop ℤ) ≤ seriesVal (coMat m₀ w₀ 0 1 * coMat m₀ w₀ 1 0) := by
      rw [seriesVal_mul]
      calc (2 : WithTop ℤ) = 1 + 1 := rfl
        _ ≤ seriesVal (coMat m₀ w₀ 0 1) + seriesVal (coMat m₀ w₀ 1 0) :=
          add_le_add hco01_val hco10_val
    have hlt : seriesVal (coMat m₀ w₀ 0 0 * coMat m₀ w₀ 1 1) <
        seriesVal (coMat m₀ w₀ 0 1 * coMat m₀ w₀ 1 0) := by
      rw [h0011]; exact lt_of_lt_of_le (by decide : (0 : WithTop ℤ) < 2) h0110
    rw [seriesVal_add_eq_min_of_ne (ne_of_lt hlt), min_eq_left hlt.le, h0011]
  obtain ⟨hco_u, hco_inv_mem, hco_inv_val, _⟩ :=
    isUnit_and_seriesVal_of_mem_range_ofMvPowerSeries hdetco_mem hdetco_val
  have hm1_eq : matM₁ m₀ w₀ = wordInvMat (u₀ ++ v₀) := by rw [matM₁_def, wordInvMat_append]
  have hd_mem : detD m₀ w₀ ∈ Set.range (ofMvPowerSeries (A := A)) := by
    rw [detD_def, Matrix.det_fin_two, CharTwo.sub_eq_add]
    exact mem_range_powSeries_add
      (mem_range_powSeries_mul (hm_mem 0 0) (hm_mem 1 1))
      (mem_range_powSeries_mul (hm_mem 0 1) (hm_mem 1 0))
  have hd_u : IsUnit (detD m₀ w₀) := by
    rw [detD_def, hm1_eq, det_wordInvMat]
    have hprod_u : ∀ w : List A, IsUnit (w.map fun a ↦ invVar a ^ 2).prod := fun w ↦ by
      induction w with
      | nil => exact isUnit_one
      | cons a rest ih =>
        rw [List.map_cons, List.prod_cons]; exact ((isUnit_invVar a).pow 2).mul ih
    exact hprod_u (u₀ ++ v₀)
  have hd_val : (4 : WithTop ℤ) ≤ seriesVal (detD m₀ w₀) := by
    rw [detD_def, hm1_eq, seriesVal_det_wordInvMat, List.length_append,
      ← show ((4 : ℤ) : WithTop ℤ) = (4 : WithTop ℤ) from rfl, WithTop.coe_le_coe]
    have hlu : 1 ≤ u₀.length := List.length_pos_iff.mpr hu₀
    have hlv : 1 ≤ v₀.length := List.length_pos_iff.mpr hv₀
    omega
  have hcoInv_mem : ∀ i j, coInv m₀ w₀ i j ∈ Set.range (ofMvPowerSeries (A := A)) := fun i j ↦ by
    rw [coInv_def, Matrix.smul_apply, smul_eq_mul]
    exact mem_range_powSeries_mul hco_inv_mem (hco_mem i j)
  exact ⟨hr_mem, hr_val, hr_u, hr_inv_mem, hr_inv_val, hco_mem, hco00_val, hco11_val, hco01_val,
    hco10_val, hdetco_mem, hdetco_val, hco_u, hco_inv_mem, hco_inv_val, hd_mem, hd_u, hd_val,
    hcoInv_mem⟩

private lemma scaleScalar_series_props {A : Type*} [Finite A] {u₀ v₀ : List A} (hu₀ : u₀ ≠ [])
    (hv₀ : v₀ ≠ []) (s : List Bool) :
    let l := scaleScalar (wordInvMat u₀) (wordInvMat v₀) s
    l ∈ Set.range (ofMvPowerSeries (A := A)) ∧
      seriesVal l = 0 ∧
      IsUnit l ∧
      Ring.inverse l ∈ Set.range (ofMvPowerSeries (A := A)) ∧
      seriesVal (Ring.inverse l) = 0 ∧
      (1 : WithTop ℤ) ≤ seriesVal (1 + l) := by
  obtain ⟨hr_mem, hr_val, _, _, _, _, _, _, _, _, hdetco_mem, hdetco_val,
    _, _, _, _, _, _, _⟩ := base_scalars_props hu₀ hv₀
  have hl_mem : scaleScalar (wordInvMat u₀) (wordInvMat v₀) s ∈
      Set.range (ofMvPowerSeries (A := A)) := by
    rw [scaleScalar_def]
    exact mem_range_powSeries_mul (mem_range_powSeries_pow hr_mem _)
      (mem_range_powSeries_pow hdetco_mem _)
  have hl_val : seriesVal (scaleScalar (wordInvMat u₀) (wordInvMat v₀) s) = 0 := by
    rw [scaleScalar_def, seriesVal_mul, seriesVal_pow, seriesVal_pow, hr_val, hdetco_val,
      smul_zero, smul_zero, add_zero]
  obtain ⟨hl_u, hl_inv_mem, hl_inv_val, h1l⟩ :=
    isUnit_and_seriesVal_of_mem_range_ofMvPowerSeries hl_mem hl_val
  exact ⟨hl_mem, hl_val, hl_u, hl_inv_mem, hl_inv_val, h1l⟩

end BaseValuations

section ConvergenceAndFrobenius

private lemma bigL_series_props {A : Type*} [Finite A] {u₀ v₀ : List A} (hu₀ : u₀ ≠ [])
    (hv₀ : v₀ ≠ []) {s : List Bool} (hs_len : 1 ≤ s.length) (hs_even : digitParity s = false)
    (hs_last : s.getLast? = some true) (q : ℕ) :
    let Lq := bigL (wordInvMat u₀) (wordInvMat v₀) s q
    Lq ∈ Set.range (ofMvPowerSeries (A := A)) ∧
      seriesVal Lq = 0 ∧
      IsUnit Lq ∧
      Ring.inverse Lq ∈ Set.range (ofMvPowerSeries (A := A)) ∧
      seriesVal (Ring.inverse Lq) = 0 := by
  obtain ⟨_, _, hr_u, _, _, _, _, _, _, _, _, _, hco_u, _, _, _, hd_u, _, _⟩ :=
    base_scalars_props hu₀ hv₀
  obtain ⟨hl_mem, hl_val, _, _, _, _⟩ := scaleScalar_series_props hu₀ hv₀ s
  have hmem_val : ∀ n,
      bigL (wordInvMat u₀) (wordInvMat v₀) s n ∈ Set.range (ofMvPowerSeries (A := A)) ∧
        seriesVal (bigL (wordInvMat u₀) (wordInvMat v₀) s n) = 0 := fun n ↦ by
    induction n with
    | zero => rw [bigL_zero]; exact ⟨⟨1, map_one _⟩, by simp⟩
    | succ n ih =>
      have hsmall : smallLIter (wordInvMat u₀) (wordInvMat v₀) s n =
          scaleScalar (wordInvMat u₀) (wordInvMat v₀) s ^ (2 ^ (n * s.length)) :=
        smallLIter_eq_pow _ _ hd_u hr_u hco_u hs_len hs_even hs_last n
      rw [bigL_succ, hsmall]
      exact ⟨mem_range_powSeries_mul ih.1 (mem_range_powSeries_pow hl_mem _),
        by rw [seriesVal_mul, ih.2, seriesVal_pow, hl_val, smul_zero, add_zero]⟩
  obtain ⟨hLq_mem, hLq_val⟩ := hmem_val q
  obtain ⟨hu, hinv_mem, hinv_val, _⟩ :=
    isUnit_and_seriesVal_of_mem_range_ofMvPowerSeries hLq_mem hLq_val
  exact ⟨hLq_mem, hLq_val, hu, hinv_mem, hinv_val⟩

/-- Convergence of the scalar renormalization products $(L_q)_q$ to a valuation-$0$ unit
$f \in \mathrm{range}(\mathrm{ofMvPowerSeries})$ satisfying $f^{2^{|s|}} l = f$. -/
theorem exists_tendsto_bigL_g {A : Type*} [Finite A] {u₀ v₀ : List A} (hu₀ : u₀ ≠ [])
    (hv₀ : v₀ ≠ []) {s : List Bool} (hs_len : 1 ≤ s.length) (hs_even : digitParity s = false)
    (hs_last : s.getLast? = some true) :
    let m₀ := wordInvMat u₀
    let w₀ := wordInvMat v₀
    ∃ f ∈ Set.range (ofMvPowerSeries (A := A)),
      seriesVal f = 0 ∧ IsUnit f ∧ f ^ (2 ^ s.length) * scaleScalar m₀ w₀ s = f ∧
      Filter.Tendsto (fun q ↦ bigL m₀ w₀ s q) Filter.atTop (nhds f) := by
  dsimp only
  set m₀ := wordInvMat u₀
  set w₀ := wordInvMat v₀
  obtain ⟨_, _, hr_u, _, _, _, _, _, _, _, _, _, hco_u, _, _, _, hd_u, _, _⟩ :=
    base_scalars_props hu₀ hv₀
  obtain ⟨_, _, _, _, _, hl_1⟩ := scaleScalar_series_props hu₀ hv₀ s
  have hcauchy : ∀ M : ℤ, ∃ N : ℕ, ∀ q ≥ N,
      (M : WithTop ℤ) ≤ seriesVal (bigL m₀ w₀ s (q + 1) - bigL m₀ w₀ s q) := fun M ↦ by
    refine ⟨M.toNat, fun q hq ↦ ?_⟩
    have hdiff : bigL m₀ w₀ s (q + 1) - bigL m₀ w₀ s q =
        bigL m₀ w₀ s q * (1 + scaleScalar m₀ w₀ s) ^ (2 ^ (q * s.length)) := by
      have hsm := smallLIter_eq_pow m₀ w₀ hd_u hr_u hco_u hs_len hs_even hs_last q
      rw [bigL_succ, hsm, CharTwo.sub_eq_add, add_pow_two_pow', one_pow]
      ring
    rw [hdiff, seriesVal_mul, (bigL_series_props hu₀ hv₀ hs_len hs_even hs_last q).2.1, zero_add,
      seriesVal_pow]
    have hpow_le : ((2 ^ (q * s.length) : ℕ) : WithTop ℤ) ≤
        (2 ^ (q * s.length)) • seriesVal (1 + scaleScalar m₀ w₀ s) := by
      simpa only [nsmul_one] using nsmul_le_nsmul_right hl_1 (2 ^ (q * s.length))
    have hlt : q < 2 ^ q := Nat.lt_two_pow_self
    have hq_le : q ≤ q * s.length := Nat.le_mul_of_pos_right q hs_len
    have hpow_mono : 2 ^ q ≤ 2 ^ (q * s.length) := Nat.pow_le_pow_right (by omega) hq_le
    have hM_le : (M : WithTop ℤ) ≤ ((2 ^ (q * s.length) : ℕ) : WithTop ℤ) := by
      rw [← WithTop.coe_natCast, WithTop.coe_le_coe]; omega
    exact le_trans hM_le hpow_le
  obtain ⟨f, hf_mem, hf_lim⟩ := exists_tendsto_mem_range_ofMvPowerSeries
    (fun q ↦ (bigL_series_props hu₀ hv₀ hs_len hs_even hs_last q).1) hcauchy
  have hf_ne : f ≠ 0 := by
    intro h0; subst h0
    obtain ⟨N, hN⟩ := (tendsto_iff_seriesVal_sub_tendsto_top.mp hf_lim) 1
    have hval := hN N le_rfl
    rw [sub_zero, (bigL_series_props hu₀ hv₀ hs_len hs_even hs_last N).2.1] at hval
    exact absurd (WithTop.coe_le_coe.mp hval) (by omega)
  obtain ⟨N₀, hN₀⟩ := (eventually_seriesVal_eq_of_tendsto hf_ne hf_lim).exists_forall_of_atTop
  have hf_val : seriesVal f = 0 :=
    (hN₀ N₀ le_rfl).symm.trans (bigL_series_props hu₀ hv₀ hs_len hs_even hs_last N₀).2.1
  have hf_frob : f ^ (2 ^ s.length) * scaleScalar m₀ w₀ s = f := by
    have hshift : (fun q ↦ bigL m₀ w₀ s (q + 1)) =
        fun q ↦ bigL m₀ w₀ s q ^ (2 ^ s.length) * scaleScalar m₀ w₀ s :=
      funext fun q ↦ bigL_succ_eq_pow_mul m₀ w₀ hd_u hr_u hco_u hs_len hs_even hs_last q
    have hlim_lhs : Filter.Tendsto (fun q ↦ bigL m₀ w₀ s (q + 1)) Filter.atTop (nhds f) :=
      hf_lim.comp (Filter.tendsto_add_atTop_nat 1)
    rw [hshift] at hlim_lhs
    exact (tendsto_nhds_unique hlim_lhs
      ((hf_lim.pow (2 ^ s.length)).mul (tendsto_const_nhds (x := scaleScalar m₀ w₀ s)))).symm
  exact ⟨f, hf_mem, hf_val,
    (isUnit_and_seriesVal_of_mem_range_ofMvPowerSeries hf_mem hf_val).1, hf_frob, hf_lim⟩

private lemma renormIter_series_props {A : Type*} [Finite A] {u₀ v₀ : List A} (hu₀ : u₀ ≠ [])
    (hv₀ : v₀ ≠ []) {s : List Bool} (hs_len : 1 ≤ s.length) (hs_even : digitParity s = false)
    (hs_last : s.getLast? = some true) (q : ℕ) :
    let m₀ := wordInvMat u₀
    let w₀ := wordInvMat v₀
    let p := (renormPair s)^[q] (m₀, w₀)
    detD p.1 p.2 = detD m₀ w₀ ^ (2 ^ (q * s.length)) ∧
      detD p.1 p.2 ∈ Set.range (ofMvPowerSeries (A := A)) ∧
      ((4 * (2 ^ (q * s.length) : ℤ) : ℤ) : WithTop ℤ) ≤ seriesVal (detD p.1 p.2) ∧
      traceR p.1 p.2 ∈ Set.range (ofMvPowerSeries (A := A)) ∧
      seriesVal (traceR p.1 p.2) = 0 ∧
      Ring.inverse (traceR p.1 p.2) ∈ Set.range (ofMvPowerSeries (A := A)) ∧
      seriesVal (Ring.inverse (traceR p.1 p.2)) = 0 ∧
      (∀ a b, coInv p.1 p.2 a b ∈ Set.range (ofMvPowerSeries (A := A))) := by
  obtain ⟨hr_mem, hr_val, hr_u, _, _, _, _, _, _, _, _, _, hco_u, _, _, hd_mem, hd_u, hd_val,
    hcoInv_mem⟩ := base_scalars_props hu₀ hv₀
  obtain ⟨hl_mem, hl_val, _, _, _, _⟩ := scaleScalar_series_props hu₀ hv₀ s
  have hdt : ∀ q',
      detD ((renormPair s)^[q'] (wordInvMat u₀, wordInvMat v₀)).1
          ((renormPair s)^[q'] (wordInvMat u₀, wordInvMat v₀)).2 =
        detD (wordInvMat u₀) (wordInvMat v₀) ^ (2 ^ (q' * s.length)) ∧
      traceR ((renormPair s)^[q'] (wordInvMat u₀, wordInvMat v₀)).1
          ((renormPair s)^[q'] (wordInvMat u₀, wordInvMat v₀)).2 ∈
        Set.range (ofMvPowerSeries (A := A)) ∧
      seriesVal (traceR ((renormPair s)^[q'] (wordInvMat u₀, wordInvMat v₀)).1
          ((renormPair s)^[q'] (wordInvMat u₀, wordInvMat v₀)).2) = 0 := fun q' ↦ by
    induction q' with
    | zero => exact ⟨by simp, hr_mem, hr_val⟩
    | succ q' ih =>
      have hiter : (renormPair s)^[q' + 1] (wordInvMat u₀, wordInvMat v₀) =
          renormPair s ((renormPair s)^[q'] (wordInvMat u₀, wordInvMat v₀)) :=
        Function.iterate_succ_apply' _ q' _
      have hu := isUnit_renormIter (wordInvMat u₀) (wordInvMat v₀) hd_u hr_u hco_u
        hs_len hs_even hs_last q'
      rw [hiter, detD_renormPair _ _ hs_last, ih.1, ← pow_mul, ← pow_add, Nat.succ_mul]
      have htr_step := traceR_renormPair
        ((renormPair s)^[q'] (wordInvMat u₀, wordInvMat v₀)).1
        ((renormPair s)^[q'] (wordInvMat u₀, wordInvMat v₀)).2 hu.2.1 hu.2.2 hs_len hs_even
        hs_last
      have hsmall : scaleScalar ((renormPair s)^[q'] (wordInvMat u₀, wordInvMat v₀)).1
          ((renormPair s)^[q'] (wordInvMat u₀, wordInvMat v₀)).2 s =
          scaleScalar (wordInvMat u₀) (wordInvMat v₀) s ^ (2 ^ (q' * s.length)) := by
        rw [← smallLIter_def]
        exact smallLIter_eq_pow (wordInvMat u₀) (wordInvMat v₀) hd_u hr_u hco_u
          hs_len hs_even hs_last q'
      rw [htr_step, hsmall]
      exact ⟨rfl, mem_range_powSeries_mul (mem_range_powSeries_pow hl_mem _) ih.2.1,
        by rw [seriesVal_mul, seriesVal_pow, hl_val, smul_zero, ih.2.2, add_zero]⟩
  rcases hdt q with ⟨hdet_eq, htr_mem, htr_val⟩
  obtain ⟨_, htr_inv_mem, htr_inv_val, _⟩ :=
    isUnit_and_seriesVal_of_mem_range_ofMvPowerSeries htr_mem htr_val
  have hdet_mem : detD ((renormPair s)^[q] (wordInvMat u₀, wordInvMat v₀)).1
      ((renormPair s)^[q] (wordInvMat u₀, wordInvMat v₀)).2 ∈
      Set.range (ofMvPowerSeries (A := A)) := by
    rw [hdet_eq]; exact mem_range_powSeries_pow hd_mem _
  have hdet_val : ((4 * (2 ^ (q * s.length) : ℤ) : ℤ) : WithTop ℤ) ≤
      seriesVal (detD ((renormPair s)^[q] (wordInvMat u₀, wordInvMat v₀)).1
        ((renormPair s)^[q] (wordInvMat u₀, wordInvMat v₀)).2) := by
    rw [hdet_eq, seriesVal_pow]
    have hmul := nsmul_le_nsmul_right hd_val (2 ^ (q * s.length))
    have h4 : (2 ^ (q * s.length)) • ((4 : ℤ) : WithTop ℤ) =
        ((4 * (2 ^ (q * s.length) : ℤ) : ℤ) : WithTop ℤ) := by
      rw [← WithTop.coe_nsmul, nsmul_eq_mul]; norm_cast; ring
    exact h4 ▸ hmul
  have hco_mem : ∀ a b, coInv ((renormPair s)^[q] (wordInvMat u₀, wordInvMat v₀)).1
      ((renormPair s)^[q] (wordInvMat u₀, wordInvMat v₀)).2 a b ∈
      Set.range (ofMvPowerSeries (A := A)) := fun a b ↦ by
    rw [coInv_renormIter _ _ hd_u hr_u hco_u hs_len hs_even hs_last q, Matrix.smul_apply,
      smul_eq_mul]
    exact mem_range_powSeries_mul
      (bigL_series_props hu₀ hv₀ hs_len hs_even hs_last q).2.2.2.1 (hcoInv_mem a b)
  exact ⟨hdet_eq, hdet_mem, hdet_val, htr_mem, htr_val, htr_inv_mem, htr_inv_val, hco_mem⟩

/-- Renormalized matrix term $c_j^{(q)} / L_q$ specialized to `m₀ = wordInvMat u₀`,
`w₀ = wordInvMat v₀`. -/
noncomputable def gSeriesTerm {A : Type*} (u₀ v₀ : List A) (s : List Bool) (q j : ℕ) :
    Matrix (Fin 2) (Fin 2) ((ZMod 2)⟦A →₀ ℤ⟧) :=
  Ring.inverse (bigL (wordInvMat u₀) (wordInvMat v₀) s q) •
    coeffCIter (wordInvMat u₀) (wordInvMat v₀) s q j

/-- Convergent matrix series $H_j = \sum_{q=0}^\infty c_j^{(q)} / L_q$ for Family $\mathcal{G}$. -/
noncomputable def gSeriesHMat {A : Type*} (u₀ v₀ : List A) (s : List Bool) (j : ℕ) :
    Matrix (Fin 2) (Fin 2) ((ZMod 2)⟦A →₀ ℤ⟧) :=
  Matrix.of fun a b ↦ ∑' q : ℕ, gSeriesTerm u₀ v₀ s q j a b

private noncomputable def gBaseMat {A : Type*} (u₀ v₀ : List A) (s : List Bool) :
    Matrix (Fin 2) (Fin 2) ((ZMod 2)⟦A →₀ ℤ⟧) :=
  if digitParity (s.take 1) then coInv (wordInvMat u₀) (wordInvMat v₀) else 1

private noncomputable def gScalarTerm {A : Type*} (u₀ v₀ : List A) (s : List Bool) (q : ℕ) :
    (ZMod 2)⟦A →₀ ℤ⟧ :=
  let p := (renormPair s)^[q] (wordInvMat u₀, wordInvMat v₀)
  detD p.1 p.2 * Ring.inverse (traceR p.1 p.2) ^ (1 - expE (s.take 1)) *
    Ring.inverse (bigL (wordInvMat u₀) (wordInvMat v₀) s q) ^ (1 + expE (s.take 1))

private noncomputable def gScalarH {A : Type*} (u₀ v₀ : List A) (s : List Bool) :
    (ZMod 2)⟦A →₀ ℤ⟧ :=
  ∑' q : ℕ, gScalarTerm u₀ v₀ s q

private lemma gSeriesTerm_one_eq_smul {A : Type*} [Finite A] {u₀ v₀ : List A} (hu₀ : u₀ ≠ [])
    (hv₀ : v₀ ≠ []) {s : List Bool} (hs_even : digitParity s = false)
    (hs_last : s.getLast? = some true) (q : ℕ) :
    gSeriesTerm u₀ v₀ s q 1 = gScalarTerm u₀ v₀ s q • gBaseMat u₀ v₀ s := by
  have hs_ne : s ≠ [] := fun h ↦ by simp [h] at hs_last
  obtain ⟨b, t, hst⟩ : ∃ b t, s = b :: t := by
    cases s with | nil => exact (hs_ne rfl).elim | cons b t => exact ⟨b, t, rfl⟩
  obtain ⟨_, _, hr_u, _, _, _, _, _, _, _, _, _, hco_u, _, _, _, hd_u, _, _⟩ :=
    base_scalars_props hu₀ hv₀
  have hs_len : 1 ≤ s.length := by subst hst; simp
  have hco := coInv_renormIter (wordInvMat u₀) (wordInvMat v₀) hd_u hr_u hco_u
    hs_len hs_even hs_last q
  subst hst
  rw [gSeriesTerm, coeffCIter_def, coeffC_def, gScalarTerm, gBaseMat]
  cases b
  · simp only [List.take_succ_cons, List.take_zero, digitParity_singleton, expE_singleton,
      Bool.false_eq_true, ↓reduceIte, Nat.sub_zero, pow_zero, pow_one, Nat.add_zero]
    rw [show (1 : ℕ) - 1 = 0 from rfl, pow_zero, pow_one,
      show (2 : ℕ) - 1 - 0 = 1 from rfl, pow_one, smul_smul]
    congr 1; ring
  · simp only [List.take_succ_cons, List.take_zero, digitParity_singleton, expE_singleton,
      ↓reduceIte, Nat.sub_self, pow_zero]
    rw [show (2 : ℕ) ^ 1 - 1 - 1 = 0 from rfl, pow_zero, pow_one, mul_one, hco,
      pow_one, smul_smul, smul_smul]
    congr 1; ring

private lemma gScalarTerm_mem_and_seriesVal {A : Type*} [Finite A] {u₀ v₀ : List A}
    (hu₀ : u₀ ≠ []) (hv₀ : v₀ ≠ []) {s : List Bool} (hs_len : 1 ≤ s.length)
    (hs_even : digitParity s = false) (hs_last : s.getLast? = some true) (q : ℕ) :
    gScalarTerm u₀ v₀ s q ∈ Set.range (ofMvPowerSeries (A := A)) ∧
      ((4 * (2 ^ (q * s.length) : ℤ) : ℤ) : WithTop ℤ) ≤ seriesVal (gScalarTerm u₀ v₀ s q) := by
  obtain ⟨_, hdet_mem, hdet_val, _, _, htr_inv_mem, htr_inv_val, _⟩ :=
    renormIter_series_props hu₀ hv₀ hs_len hs_even hs_last q
  obtain ⟨_, _, _, hL_inv_mem, hL_inv_val⟩ := bigL_series_props hu₀ hv₀ hs_len hs_even hs_last q
  rw [gScalarTerm]
  refine ⟨mem_range_powSeries_mul
    (mem_range_powSeries_mul hdet_mem (mem_range_powSeries_pow htr_inv_mem _))
    (mem_range_powSeries_pow hL_inv_mem _), ?_⟩
  rw [seriesVal_mul, seriesVal_mul, seriesVal_pow, seriesVal_pow, htr_inv_val, hL_inv_val,
    smul_zero, smul_zero, add_zero, add_zero]
  exact hdet_val

private lemma summable_gScalarTerm {A : Type*} [Finite A] {u₀ v₀ : List A} (hu₀ : u₀ ≠ [])
    (hv₀ : v₀ ≠ []) {s : List Bool} (hs_len : 1 ≤ s.length) (hs_even : digitParity s = false)
    (hs_last : s.getLast? = some true) :
    Summable (fun q ↦ gScalarTerm u₀ v₀ s q) ∧
      gScalarH u₀ v₀ s ∈ Set.range (ofMvPowerSeries (A := A)) :=
  summable_and_tsum_mem_range_ofMvPowerSeries
    (fun q ↦ (gScalarTerm_mem_and_seriesVal hu₀ hv₀ hs_len hs_even hs_last q).1)
    fun M ↦ ⟨M.toNat, fun q hq ↦ by
      have hv := (gScalarTerm_mem_and_seriesVal hu₀ hv₀ hs_len hs_even hs_last q).2
      have hlt : q < 2 ^ q := Nat.lt_two_pow_self
      have hq_le : q ≤ q * s.length := Nat.le_mul_of_pos_right q hs_len
      have hpow_mono : 2 ^ q ≤ 2 ^ (q * s.length) := Nat.pow_le_pow_right (by omega) hq_le
      have hpow_int : (M : ℤ) ≤ 4 * (2 ^ (q * s.length) : ℤ) := by
        have hnat : M.toNat ≤ 4 * 2 ^ (q * s.length) := by omega
        have : (M.toNat : ℤ) ≤ 4 * (2 ^ (q * s.length) : ℤ) := by exact_mod_cast hnat
        omega
      exact le_trans (WithTop.coe_le_coe.mpr hpow_int) hv⟩

private lemma gSeriesTerm_mem_and_seriesVal {A : Type*} [Finite A] {u₀ v₀ : List A}
    (hu₀ : u₀ ≠ []) (hv₀ : v₀ ≠ []) {s : List Bool} (hs_len : 1 ≤ s.length)
    (hs_even : digitParity s = false) (hs_last : s.getLast? = some true) (q j : ℕ)
    (a b : Fin 2) :
    gSeriesTerm u₀ v₀ s q j a b ∈ Set.range (ofMvPowerSeries (A := A)) ∧
      ((4 * (2 ^ (q * s.length) : ℤ) : ℤ) : WithTop ℤ) ≤
        seriesVal (gSeriesTerm u₀ v₀ s q j a b) := by
  obtain ⟨_, hdet_mem, hdet_val, _, _, htr_inv_mem, htr_inv_val, hco_mem⟩ :=
    renormIter_series_props hu₀ hv₀ hs_len hs_even hs_last q
  obtain ⟨_, _, _, hL_inv_mem, hL_inv_val⟩ := bigL_series_props hu₀ hv₀ hs_len hs_even hs_last q
  have hco_pow := mem_range_powSeries_matPow hco_mem (expE (s.take j)) a b
  rw [gSeriesTerm, coeffCIter_def, coeffC_def, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
    smul_eq_mul]
  refine ⟨mem_range_powSeries_mul hL_inv_mem
    (mem_range_powSeries_mul
      (mem_range_powSeries_mul (mem_range_powSeries_pow hdet_mem _)
        (mem_range_powSeries_pow htr_inv_mem _)) hco_pow), ?_⟩
  rw [seriesVal_mul, hL_inv_val, zero_add, seriesVal_mul, seriesVal_mul, seriesVal_pow,
    seriesVal_pow, htr_inv_val, smul_zero, add_zero]
  set p := (renormPair s)^[q] (wordInvMat u₀, wordInvMat v₀)
  have hco_nn : (0 : WithTop ℤ) ≤
      seriesVal ((coInv p.1 p.2 ^ expE (s.take j)) a b) :=
    zero_le_seriesVal_of_mem_range_ofMvPowerSeries hco_pow
  have hd_ge : ((4 * (2 ^ (q * s.length) : ℤ) : ℤ) : WithTop ℤ) ≤
      (2 ^ (j - 1)) • seriesVal (detD p.1 p.2) := by
    have h1 : 1 ≤ 2 ^ (j - 1) := Nat.one_le_two_pow
    have hmul := nsmul_le_nsmul_right hdet_val (2 ^ (j - 1))
    have hpow_le : ((4 * (2 ^ (q * s.length) : ℤ) : ℤ) : WithTop ℤ) ≤
        (2 ^ (j - 1)) • ((4 * (2 ^ (q * s.length) : ℤ) : ℤ) : WithTop ℤ) := by
      rw [← WithTop.coe_nsmul, nsmul_eq_mul, WithTop.coe_le_coe]
      exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast h1)
    exact le_trans hpow_le hmul
  calc ((4 * (2 ^ (q * s.length) : ℤ) : ℤ) : WithTop ℤ)
      = ((4 * (2 ^ (q * s.length) : ℤ) : ℤ) : WithTop ℤ) + 0 := (add_zero _).symm
    _ ≤ (2 ^ (j - 1)) • seriesVal (detD p.1 p.2) +
          seriesVal ((coInv p.1 p.2 ^ expE (s.take j)) a b) :=
        add_le_add hd_ge hco_nn

/-- Summability of `q ↦ gSeriesTerm u₀ v₀ s q j a b`, membership of `gSeriesHMat u₀ v₀ s j a b`
in $\mathrm{range}(\mathrm{ofMvPowerSeries})$, and the lower bound $\mathrm{val} \ge 4$. -/
theorem summable_gSeriesTerm {A : Type*} [Finite A] {u₀ v₀ : List A} (hu₀ : u₀ ≠ [])
    (hv₀ : v₀ ≠ []) {s : List Bool} (hs_len : 1 ≤ s.length) (hs_even : digitParity s = false)
    (hs_last : s.getLast? = some true) (j : ℕ) (a b : Fin 2) :
    Summable (fun q ↦ gSeriesTerm u₀ v₀ s q j a b) ∧
      gSeriesHMat u₀ v₀ s j a b ∈ Set.range (ofMvPowerSeries (A := A)) ∧
      (4 : WithTop ℤ) ≤ seriesVal (gSeriesHMat u₀ v₀ s j a b) := by
  obtain ⟨hsum, hmem⟩ := summable_and_tsum_mem_range_ofMvPowerSeries
    (fun q ↦ (gSeriesTerm_mem_and_seriesVal hu₀ hv₀ hs_len hs_even hs_last q j a b).1)
    fun M ↦ ⟨M.toNat, fun q hq ↦ by
      have hv := (gSeriesTerm_mem_and_seriesVal hu₀ hv₀ hs_len hs_even hs_last q j a b).2
      have hlt : q < 2 ^ q := Nat.lt_two_pow_self
      have hq_le : q ≤ q * s.length := Nat.le_mul_of_pos_right q hs_len
      have hpow_mono : 2 ^ q ≤ 2 ^ (q * s.length) := Nat.pow_le_pow_right (by omega) hq_le
      have hpow_int : (M : ℤ) ≤ 4 * (2 ^ (q * s.length) : ℤ) := by
        have hnat : M.toNat ≤ 4 * 2 ^ (q * s.length) := by omega
        have : (M.toNat : ℤ) ≤ 4 * (2 ^ (q * s.length) : ℤ) := by exact_mod_cast hnat
        omega
      exact le_trans (WithTop.coe_le_coe.mpr hpow_int) hv⟩
  have hval4 : (4 : WithTop ℤ) ≤ seriesVal (gSeriesHMat u₀ v₀ s j a b) := by
    change (4 : WithTop ℤ) ≤ seriesVal (∑' q : ℕ, gSeriesTerm u₀ v₀ s q j a b)
    refine le_seriesVal_tsum hsum fun q ↦ ?_
    have hv := (gSeriesTerm_mem_and_seriesVal hu₀ hv₀ hs_len hs_even hs_last q j a b).2
    have h4_le : (4 : ℤ) ≤ 4 * (2 ^ (q * s.length) : ℤ) := by
      have : (1 : ℤ) ≤ (2 ^ (q * s.length) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
      nlinarith
    exact le_trans (WithTop.coe_le_coe.mpr h4_le) hv
  exact ⟨hsum, hmem, hval4⟩

private lemma gSeriesHMat_eq_pow_mul {A : Type*} [Finite A] {u₀ v₀ : List A} (hu₀ : u₀ ≠ [])
    (hv₀ : v₀ ≠ []) {s : List Bool} (hs_len : 1 ≤ s.length) (hs_even : digitParity s = false)
    (hs_last : s.getLast? = some true) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ s.length) :
    let m₀ := wordInvMat u₀
    let w₀ := wordInvMat v₀
    gSeriesHMat u₀ v₀ s j =
      gScalarH u₀ v₀ s ^ (2 ^ (j - 1)) •
        (gBaseMat u₀ v₀ s ^ (2 ^ (j - 1)) *
          (coeffC m₀ w₀ s j * c₁Inv m₀ w₀ s ^ (2 ^ (j - 1)))) := by
  dsimp only
  set m₀ := wordInvMat u₀
  set w₀ := wordInvMat v₀
  set C := gBaseMat u₀ v₀ s ^ (2 ^ (j - 1)) *
    (coeffC m₀ w₀ s j * c₁Inv m₀ w₀ s ^ (2 ^ (j - 1)))
  obtain ⟨_, _, hr_u, _, _, _, _, _, _, _, _, _, hco_u, _, _, _, hd_u, _, _⟩ :=
    base_scalars_props hu₀ hv₀
  have hsum := (summable_gScalarTerm hu₀ hv₀ hs_len hs_even hs_last).1
  obtain ⟨hsum_pow, htsum_pow⟩ := tsum_pow_two_pow hsum (j - 1)
  have hterm : ∀ q, gSeriesTerm u₀ v₀ s q j =
      gScalarTerm u₀ v₀ s q ^ (2 ^ (j - 1)) • C := fun q ↦ by
    have hlem :=
      (coeffCIter_mul_c₁Inv_pow m₀ w₀ hd_u hr_u hco_u hs_len hs_even hs_last hj1 hj2 q).2
    change gSeriesTerm u₀ v₀ s q j =
        gSeriesTerm u₀ v₀ s q 1 ^ (2 ^ (j - 1)) *
          (coeffC m₀ w₀ s j * c₁Inv m₀ w₀ s ^ (2 ^ (j - 1)))
      at hlem
    rw [hlem, gSeriesTerm_one_eq_smul hu₀ hv₀ hs_even hs_last q, smul_pow, smul_mul_assoc]
  ext a b
  simp only [gSeriesHMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hterm]
  have hhas := hsum_pow.hasSum.mul_right (C a b)
  rw [hhas.tsum_eq, ← htsum_pow, gScalarH]

private lemma gScalarH_frobenius_eq {A : Type*} [Finite A] {u₀ v₀ : List A} (hu₀ : u₀ ≠ [])
    (hv₀ : v₀ ≠ []) {s : List Bool} (hs_len : 1 ≤ s.length) (hs_even : digitParity s = false)
    (hs_last : s.getLast? = some true) :
    let m₀ := wordInvMat u₀
    let w₀ := wordInvMat v₀
    let α :=
      if digitParity (s.take 1) then
        Ring.inverse (scaleScalar m₀ w₀ s) ^ 2
      else
        traceR m₀ w₀ ^ (2 ^ s.length - 1) * Ring.inverse (scaleScalar m₀ w₀ s) ^ 2
    gScalarH u₀ v₀ s ^ (2 ^ s.length) * α + gScalarH u₀ v₀ s + gScalarTerm u₀ v₀ s 0 = 0 := by
  dsimp only
  set m₀ := wordInvMat u₀
  set w₀ := wordInvMat v₀
  let α : (ZMod 2)⟦A →₀ ℤ⟧ :=
    if digitParity (s.take 1) then
      Ring.inverse (scaleScalar m₀ w₀ s) ^ 2
    else
      traceR m₀ w₀ ^ (2 ^ s.length - 1) * Ring.inverse (scaleScalar m₀ w₀ s) ^ 2
  obtain ⟨_, _, hr_u, _, _, _, _, _, _, _, _, _, hco_u, _, _, _, hd_u, _, _⟩ :=
    base_scalars_props hu₀ hv₀
  have hterm : ∀ q : ℕ,
      gScalarTerm u₀ v₀ s q ^ (2 ^ s.length) * α = gScalarTerm u₀ v₀ s (q + 1) := by
    intro q
    obtain ⟨hrel, hratio⟩ :=
      coeffCIter_one_succ_mul_c₁Inv_pow m₀ w₀ hd_u hr_u hco_u hs_len hs_even hs_last q
    have heq := hrel.trans (congrArg _ hratio)
    change gSeriesTerm u₀ v₀ s (q + 1) 1 = gSeriesTerm u₀ v₀ s q 1 ^ (2 ^ s.length) * _ at heq
    rw [gSeriesTerm_one_eq_smul hu₀ hv₀ hs_even hs_last (q + 1),
      gSeriesTerm_one_eq_smul hu₀ hv₀ hs_even hs_last q] at heq
    cases hpar : digitParity (s.take 1)
    · have hbase : gBaseMat u₀ v₀ s = 1 := by simp [gBaseMat, hpar]
      have hα : α =
          traceR m₀ w₀ ^ (2 ^ s.length - 1) * Ring.inverse (scaleScalar m₀ w₀ s) ^ 2 := by
        simp [α, hpar]
      simp only [hpar, Bool.false_eq_true, ↓reduceIte, hbase, smul_pow, one_pow,
        mul_smul_comm, mul_one, smul_smul] at heq
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ((ZMod 2)⟦A →₀ ℤ⟧) ↦ M 0 0) heq
      simpa [hα, mul_comm] using h00.symm
    · have hbase : gBaseMat u₀ v₀ s = coInv m₀ w₀ := by simp [gBaseMat, hpar]; rfl
      have hα : α = Ring.inverse (scaleScalar m₀ w₀ s) ^ 2 := by simp [α, hpar]
      have h1k : 1 ≤ 2 ^ s.length := Nat.one_le_two_pow
      have hpow_co : coInv m₀ w₀ ^ (2 ^ s.length) * coMat m₀ w₀ ^ (2 ^ s.length - 1) =
          coInv m₀ w₀ := by
        calc coInv m₀ w₀ ^ (2 ^ s.length) * coMat m₀ w₀ ^ (2 ^ s.length - 1)
            = (coInv m₀ w₀ * coInv m₀ w₀ ^ (2 ^ s.length - 1)) *
                coMat m₀ w₀ ^ (2 ^ s.length - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel h1k]
          _ = coInv m₀ w₀ * (coInv m₀ w₀ ^ (2 ^ s.length - 1) *
                coMat m₀ w₀ ^ (2 ^ s.length - 1)) := by rw [mul_assoc]
          _ = coInv m₀ w₀ * (coInv m₀ w₀ * coMat m₀ w₀) ^ (2 ^ s.length - 1) := by
              have hcomm : Commute (coInv m₀ w₀) (coMat m₀ w₀) := coInv_mul_coMat_comm m₀ w₀
              rw [← hcomm.mul_pow]
          _ = coInv m₀ w₀ := by rw [coInv_mul_coMat m₀ w₀ hco_u, one_pow, mul_one]
      simp only [hpar, ↓reduceIte, hbase, smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul,
        hpow_co] at heq
      have hmul := congrArg (fun M : Matrix (Fin 2) (Fin 2) ((ZMod 2)⟦A →₀ ℤ⟧) ↦
        (M * coMat m₀ w₀) 0 0) heq
      simp only [smul_mul_assoc, coInv_mul_coMat m₀ w₀ hco_u, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one] at hmul
      simpa [hα, mul_comm] using hmul.symm
  have hsum := (summable_gScalarTerm hu₀ hv₀ hs_len hs_even hs_last).1
  obtain ⟨hsum_pow, htsum_pow⟩ := tsum_pow_two_pow hsum s.length
  have hmul_has : HasSum (fun q ↦ gScalarTerm u₀ v₀ s q ^ (2 ^ s.length) * α)
      ((∑' q, gScalarTerm u₀ v₀ s q ^ (2 ^ s.length)) * α) :=
    hsum_pow.hasSum.mul_right α
  have hsum_shift : (∑' q : ℕ, gScalarTerm u₀ v₀ s (q + 1)) =
      gScalarH u₀ v₀ s + gScalarTerm u₀ v₀ s 0 := by
    have hsplit := hsum.tsum_eq_zero_add
    change gScalarH u₀ v₀ s = gScalarTerm u₀ v₀ s 0 + ∑' q, gScalarTerm u₀ v₀ s (q + 1) at hsplit
    rw [hsplit, add_comm (gScalarTerm u₀ v₀ s 0), add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have heq_mul : gScalarH u₀ v₀ s ^ (2 ^ s.length) * α =
      gScalarH u₀ v₀ s + gScalarTerm u₀ v₀ s 0 := by
    calc gScalarH u₀ v₀ s ^ (2 ^ s.length) * α
        = (∑' q, gScalarTerm u₀ v₀ s q ^ (2 ^ s.length)) * α := by rw [gScalarH, htsum_pow]
      _ = ∑' q, gScalarTerm u₀ v₀ s q ^ (2 ^ s.length) * α := hmul_has.tsum_eq.symm
      _ = gScalarH u₀ v₀ s + gScalarTerm u₀ v₀ s 0 := by simp only [hterm, hsum_shift]
  rw [heq_mul]
  calc gScalarH u₀ v₀ s + gScalarTerm u₀ v₀ s 0 + gScalarH u₀ v₀ s + gScalarTerm u₀ v₀ s 0
      = (gScalarH u₀ v₀ s + gScalarH u₀ v₀ s) +
          (gScalarTerm u₀ v₀ s 0 + gScalarTerm u₀ v₀ s 0) := by ring
    _ = 0 := by simp only [CharTwo.add_self_eq_zero]

/-- Entrywise convergence of the subsequence $(m_{1 s^q})_q$ to
$f \cdot (m_1 + \sum_{j=1}^{|s|} H_j)$ when $s$ is nonempty, has even digit parity, and ends in
`true`. -/
theorem exists_tendsto_matM_replicate {A : Type*} [Finite A] {u₀ v₀ : List A} (hu₀ : u₀ ≠ [])
    (hv₀ : v₀ ≠ []) {s : List Bool} (hs_len : 1 ≤ s.length) (hs_even : digitParity s = false)
    (hs_last : s.getLast? = some true) :
    let m₀ := wordInvMat u₀
    let w₀ := wordInvMat v₀
    ∃ f : (ZMod 2)⟦A →₀ ℤ⟧,
      f ∈ Set.range (ofMvPowerSeries (A := A)) ∧
      seriesVal f = 0 ∧ IsUnit f ∧ f ^ (2 ^ s.length) * scaleScalar m₀ w₀ s = f ∧
      ∃ Mlim : Matrix (Fin 2) (Fin 2) ((ZMod 2)⟦A →₀ ℤ⟧),
        Mlim = f • (matM₁ m₀ w₀ + ∑ j ∈ Finset.Icc 1 s.length, gSeriesHMat u₀ v₀ s j) ∧
        ∀ a b, Filter.Tendsto (fun q ↦ matM m₀ w₀ (List.replicate q s).flatten a b)
          Filter.atTop (nhds (Mlim a b)) := by
  obtain ⟨_, _, hr_u, _, _, _, _, _, _, _, _, _, hco_u, _, _, _, hd_u, _, _⟩ :=
    base_scalars_props hu₀ hv₀
  obtain ⟨f, hf_mem, hf_val, hf_unit, hf_frob, hf_lim⟩ :=
    exists_tendsto_bigL_g hu₀ hv₀ hs_len hs_even hs_last
  let m₀ := wordInvMat u₀
  let w₀ := wordInvMat v₀
  let Mlim : Matrix (Fin 2) (Fin 2) ((ZMod 2)⟦A →₀ ℤ⟧) :=
    f • (matM₁ m₀ w₀ + ∑ j ∈ Finset.Icc 1 s.length, gSeriesHMat u₀ v₀ s j)
  refine ⟨f, hf_mem, hf_val, hf_unit, hf_frob, Mlim, rfl, fun a b ↦ ?_⟩
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have hmat_entry : ∀ q : ℕ, matM (wordInvMat u₀) (wordInvMat v₀)
      (List.replicate (q + 1) s).flatten a b =
      bigL (wordInvMat u₀) (wordInvMat v₀) s (q + 1) *
        (matM₁ m₀ w₀ a b +
          ∑ j ∈ Finset.Icc 1 s.length, ∑ r ∈ Finset.range (q + 1), gSeriesTerm u₀ v₀ s r j a b) :=
    fun q ↦ by
      rw [matM_replicate_eq_bigL_smul_add_sum (wordInvMat u₀) (wordInvMat v₀) hd_u hr_u hco_u
          hs_len hs_even hs_last (Nat.succ_pos q),
        Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, smul_eq_mul]
      congr 2
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.sum_apply]
      rfl
  have hlim_sum :
      Filter.Tendsto
        (fun q ↦ matM₁ m₀ w₀ a b +
          ∑ j ∈ Finset.Icc 1 s.length, ∑ r ∈ Finset.range (q + 1), gSeriesTerm u₀ v₀ s r j a b)
        Filter.atTop
        (nhds (matM₁ m₀ w₀ a b +
          ∑ j ∈ Finset.Icc 1 s.length, gSeriesHMat u₀ v₀ s j a b)) := by
    refine tendsto_const_nhds.add (tendsto_finsetSum (Finset.Icc 1 s.length) fun j _ ↦ ?_)
    have hsum_j := (summable_gSeriesTerm hu₀ hv₀ hs_len hs_even hs_last j a b).1
    exact hsum_j.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
  have hMlim_entry : Mlim a b = f * (matM₁ m₀ w₀ a b +
      ∑ j ∈ Finset.Icc 1 s.length, gSeriesHMat u₀ v₀ s j a b) := by
    simp only [Mlim, Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, smul_eq_mul]
  rw [hMlim_entry]
  change Filter.Tendsto (fun q ↦ matM (wordInvMat u₀) (wordInvMat v₀)
      (List.replicate (q + 1) s).flatten a b) Filter.atTop
    (nhds (f * (matM₁ m₀ w₀ a b + ∑ j ∈ Finset.Icc 1 s.length, gSeriesHMat u₀ v₀ s j a b)))
  simpa only [hmat_entry, Function.comp_apply] using
    (hf_lim.comp (Filter.tendsto_add_atTop_nat 1)).mul hlim_sum

end ConvergenceAndFrobenius

section Algebraicity

private def InRat {A : Type*} [Finite A] (x : (ZMod 2)⟦A →₀ ℤ⟧) : Prop :=
  ∃ r : FractionRing (MvPolynomial A (ZMod 2)), ratToSeriesFrac r = toSeriesFrac x

private lemma inRat_zero {A : Type*} [Finite A] : InRat (0 : (ZMod 2)⟦A →₀ ℤ⟧) := ⟨0, by simp⟩
private lemma inRat_one {A : Type*} [Finite A] : InRat (1 : (ZMod 2)⟦A →₀ ℤ⟧) := ⟨1, by simp⟩

private lemma inRat_add {A : Type*} [Finite A] {x y : (ZMod 2)⟦A →₀ ℤ⟧} (hx : InRat x)
    (hy : InRat y) : InRat (x + y) := by
  rcases hx with ⟨rx, hrx⟩; rcases hy with ⟨ry, hry⟩
  exact ⟨rx + ry, by rw [RingHom.map_add, RingHom.map_add, hrx, hry]⟩

private lemma inRat_sub {A : Type*} [Finite A] {x y : (ZMod 2)⟦A →₀ ℤ⟧} (hx : InRat x)
    (hy : InRat y) : InRat (x - y) := by
  rcases hx with ⟨rx, hrx⟩; rcases hy with ⟨ry, hry⟩
  exact ⟨rx - ry, by rw [RingHom.map_sub, RingHom.map_sub, hrx, hry]⟩

private lemma inRat_mul {A : Type*} [Finite A] {x y : (ZMod 2)⟦A →₀ ℤ⟧} (hx : InRat x)
    (hy : InRat y) : InRat (x * y) := by
  rcases hx with ⟨rx, hrx⟩; rcases hy with ⟨ry, hry⟩
  exact ⟨rx * ry, by rw [RingHom.map_mul, RingHom.map_mul, hrx, hry]⟩

private lemma inRat_pow {A : Type*} [Finite A] {x : (ZMod 2)⟦A →₀ ℤ⟧} (hx : InRat x) (m : ℕ) :
    InRat (x ^ m) := by
  rcases hx with ⟨rx, hrx⟩; exact ⟨rx ^ m, by rw [RingHom.map_pow, RingHom.map_pow, hrx]⟩

private lemma inRat_ringInverse {A : Type*} [Finite A] {x : (ZMod 2)⟦A →₀ ℤ⟧} (hx : IsUnit x)
    (hmem : InRat x) : InRat (Ring.inverse x) := by
  rcases hmem with ⟨r, hr⟩
  refine ⟨r⁻¹, ?_⟩
  rw [map_inv₀, hr]
  exact inv_eq_of_mul_eq_one_right
    (by rw [← RingHom.map_mul, Ring.mul_inverse_cancel x hx, map_one])

private lemma inRat_invVar {A : Type*} [Finite A] (a : A) : InRat (invVar a) := by
  let x : FractionRing (MvPolynomial A (ZMod 2)) :=
    algebraMap (MvPolynomial A (ZMod 2)) _ (MvPolynomial.X a)
  refine ⟨x⁻¹, ?_⟩
  rw [map_inv₀, ratToSeriesFrac_algebraMap, ofMvPolynomial_X]
  exact inv_eq_of_mul_eq_one_right (by rw [← RingHom.map_mul, formalVar_mul_invVar, map_one])

private lemma inRat_wordInvMat {A : Type*} [Finite A] (w : List A) (i j : Fin 2) :
    InRat (wordInvMat w i j) := by
  induction w generalizing i j with
  | nil =>
    fin_cases i <;> fin_cases j
    · change InRat (wordInvMat ([] : List A) 0 0); simpa using inRat_one
    · change InRat (wordInvMat ([] : List A) 0 1); simpa using inRat_zero
    · change InRat (wordInvMat ([] : List A) 1 0); simpa using inRat_zero
    · change InRat (wordInvMat ([] : List A) 1 1); simpa using inRat_one
  | cons a rest ih =>
    fin_cases j
    · change InRat (wordInvMat (a :: rest) i 0)
      have he : wordInvMat (a :: rest) i 0 =
          wordInvMat rest i 0 + wordInvMat rest i 1 * invVar a := by
        simp [wordInvMat_cons, Matrix.mul_apply, Fin.sum_univ_two]
      rw [he]; exact inRat_add (ih i 0) (inRat_mul (ih i 1) (inRat_invVar a))
    · change InRat (wordInvMat (a :: rest) i 1)
      have he : wordInvMat (a :: rest) i 1 = wordInvMat rest i 0 * invVar a := by
        simp [wordInvMat_cons, Matrix.mul_apply, Fin.sum_univ_two]
      rw [he]; exact inRat_mul (ih i 0) (inRat_invVar a)

private lemma inRat_matMul {A : Type*} [Finite A] {M N : Matrix (Fin 2) (Fin 2) ((ZMod 2)⟦A →₀ ℤ⟧)}
    (hM : ∀ i j, InRat (M i j)) (hN : ∀ i j, InRat (N i j)) :
    ∀ i j, InRat ((M * N) i j) := fun i j ↦ by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  exact inRat_add (inRat_mul (hM i 0) (hN 0 j)) (inRat_mul (hM i 1) (hN 1 j))

private lemma inRat_matPow {A : Type*} [Finite A] {M : Matrix (Fin 2) (Fin 2) ((ZMod 2)⟦A →₀ ℤ⟧)}
    (hM : ∀ i j, InRat (M i j)) (n : ℕ) : ∀ i j, InRat ((M ^ n) i j) := by
  induction n with
  | zero =>
    intro i j; fin_cases i <;> fin_cases j <;> simp only [pow_zero]
    · simpa using inRat_one
    · simpa using inRat_zero
    · simpa using inRat_zero
    · simpa using inRat_one
  | succ n ih => rw [pow_succ]; exact inRat_matMul ih hM

private lemma inRat_base_pieces {A : Type*} [Finite A] {u₀ v₀ : List A} (hu₀ : u₀ ≠ [])
    (hv₀ : v₀ ≠ []) (s : List Bool) :
    let m₀ := wordInvMat u₀
    let w₀ := wordInvMat v₀
    (∀ i j, InRat (matM₁ m₀ w₀ i j)) ∧
      (∀ i j, InRat (matW₁ m₀ w₀ i j)) ∧
      InRat (detD m₀ w₀) ∧
      InRat (traceR m₀ w₀) ∧
      InRat (Ring.inverse (traceR m₀ w₀)) ∧
      (∀ i j, InRat (coMat m₀ w₀ i j)) ∧
      (∀ i j, InRat (coInv m₀ w₀ i j)) ∧
      InRat (scaleScalar m₀ w₀ s) ∧
      InRat (Ring.inverse (scaleScalar m₀ w₀ s)) ∧
      (∀ j i' j', InRat (coeffC m₀ w₀ s j i' j')) ∧
      (∀ i j, InRat (c₁Inv m₀ w₀ s i j)) ∧
      (∀ i j, InRat (gBaseMat u₀ v₀ s i j)) := by
  obtain ⟨_, _, hr_u, _, _, _, _, _, _, _, _, _, hco_u, _, _, _, hd_u, _, _⟩ :=
    base_scalars_props hu₀ hv₀
  obtain ⟨_, _, hl_u, _, _, _⟩ := scaleScalar_series_props hu₀ hv₀ s
  have hm1 : ∀ i j, InRat (matM₁ (wordInvMat u₀) (wordInvMat v₀) i j) := fun i j ↦ by
    rw [matM₁_def, ← wordInvMat_append]; exact inRat_wordInvMat (u₀ ++ v₀) i j
  have hw1 : ∀ i j, InRat (matW₁ (wordInvMat u₀) (wordInvMat v₀) i j) := fun i j ↦ by
    rw [matW₁_def, ← wordInvMat_append]; exact inRat_wordInvMat (v₀ ++ u₀) i j
  have hd : InRat (detD (wordInvMat u₀) (wordInvMat v₀)) := by
    rw [detD_def, Matrix.det_fin_two]
    exact inRat_sub (inRat_mul (hm1 0 0) (hm1 1 1)) (inRat_mul (hm1 0 1) (hm1 1 0))
  have hr : InRat (traceR (wordInvMat u₀) (wordInvMat v₀)) := by
    simp only [traceR_def, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    exact inRat_add (hm1 0 0) (hm1 1 1)
  have hrinv : InRat (Ring.inverse (traceR (wordInvMat u₀) (wordInvMat v₀))) :=
    inRat_ringInverse hr_u hr
  have hco : ∀ i j, InRat (coMat (wordInvMat u₀) (wordInvMat v₀) i j) := fun i j ↦ by
    rw [coMat_def, Matrix.add_apply, Matrix.add_apply]
    refine inRat_add (inRat_add (hm1 i j) (hw1 i j)) ?_
    fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply, hr, inRat_zero]
  have hdetco : InRat (coMat (wordInvMat u₀) (wordInvMat v₀)).det := by
    rw [Matrix.det_fin_two]
    exact inRat_sub (inRat_mul (hco 0 0) (hco 1 1)) (inRat_mul (hco 0 1) (hco 1 0))
  have hcoInv : ∀ i j, InRat (coInv (wordInvMat u₀) (wordInvMat v₀) i j) := fun i j ↦ by
    rw [coInv_def, Matrix.smul_apply, smul_eq_mul]
    exact inRat_mul (inRat_ringInverse hco_u hdetco) (hco i j)
  have hl : InRat (scaleScalar (wordInvMat u₀) (wordInvMat v₀) s) := by
    rw [scaleScalar_def]; exact inRat_mul (inRat_pow hr _) (inRat_pow hdetco _)
  have hlinv : InRat (Ring.inverse (scaleScalar (wordInvMat u₀) (wordInvMat v₀) s)) :=
    inRat_ringInverse hl_u hl
  have hc : ∀ j i' j', InRat (coeffC (wordInvMat u₀) (wordInvMat v₀) s j i' j') :=
      fun j i' j' ↦ by
    rw [coeffC_def, Matrix.smul_apply, smul_eq_mul]
    exact inRat_mul (inRat_mul (inRat_pow hd _) (inRat_pow hrinv _))
      (inRat_matPow hcoInv _ i' j')
  have hc1inv : ∀ i j, InRat (c₁Inv (wordInvMat u₀) (wordInvMat v₀) s i j) := fun i j ↦ by
    rw [c₁Inv_def]
    split_ifs
    · rw [Matrix.smul_apply, smul_eq_mul]
      exact inRat_mul (inRat_ringInverse hd_u hd) (hco i j)
    · rw [Matrix.smul_apply, smul_eq_mul]
      refine inRat_mul (inRat_mul (inRat_ringInverse hd_u hd) hr) ?_
      fin_cases i <;> fin_cases j <;> simp [inRat_one, inRat_zero]
  have hgbase : ∀ i j, InRat (gBaseMat u₀ v₀ s i j) := fun i j ↦ by
    rw [gBaseMat]
    split_ifs
    · exact hcoInv i j
    · fin_cases i <;> fin_cases j <;> simp [inRat_one, inRat_zero]
  exact ⟨hm1, hw1, hd, hr, hrinv, hco, hcoInv, hl, hlinv, hc, hc1inv, hgbase⟩

private lemma isAlgebraic_cf_seqG_of_head_true {A : Type*} [Finite A] {u₀ v₀ : List A}
    (hu₀ : u₀ ≠ []) (hv₀ : v₀ ≠ []) {Υ' : ℕ → Bool} {k : ℕ} (hk : 0 < k) (h0 : Υ' 0 = true)
    (hper : Function.Periodic Υ' k)
    (hs_even : digitParity ((List.range k).map (fun j ↦ Υ' (j + 1))) = false)
    (hs_last : ((List.range k).map (fun j ↦ Υ' (j + 1))).getLast? = some true) :
    IsAlgebraic (FractionRing (MvPolynomial A (ZMod 2)))
        (toSeriesFrac (cf (seqG u₀ v₀ Υ' hu₀ hv₀))) ∧
      (minpoly (FractionRing (MvPolynomial A (ZMod 2)))
        (toSeriesFrac (cf (seqG u₀ v₀ Υ' hu₀ hv₀)))).natDegree ≤ 2 ^ k := by
  let s : List Bool := (List.range k).map (fun j ↦ Υ' (j + 1))
  have hs_len : s.length = k := by simp [s]
  have hs_len_ge : 1 ≤ s.length := by omega
  let m₀ := wordInvMat u₀
  let w₀ := wordInvMat v₀
  obtain ⟨f, _, _, hf_unit, _, Mlim, hMlim_eq, hf_lim⟩ :=
    exists_tendsto_matM_replicate hu₀ hv₀ hs_len_ge hs_even hs_last
  let Nlim : Matrix (Fin 2) (Fin 2) ((ZMod 2)⟦A →₀ ℤ⟧) :=
    matM₁ m₀ w₀ + ∑ j ∈ Finset.Icc 1 s.length, gSeriesHMat u₀ v₀ s j
  have hMN : Mlim = f • Nlim := hMlim_eq
  let ns : ℕ → ℕ := fun q ↦ (wordGU u₀ v₀ Υ' (1 + q * k)).length - 1
  have hns : Filter.Tendsto ns Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun q ↦ ?_) Filter.tendsto_id
    dsimp only [ns, id_eq]
    have hpow := two_pow_le_length_wordGU Υ' hu₀ hv₀ (1 + q * k)
    have hlt : 1 + q * k < 2 ^ (1 + q * k) := Nat.lt_two_pow_self
    have hqk : q ≤ q * k := Nat.le_mul_of_pos_right q hk
    omega
  have hcfMat_eq : ∀ q : ℕ, cfMat (seqG u₀ v₀ Υ' hu₀ hv₀) (ns q) =
      matM m₀ w₀ (List.replicate q s).flatten := fun q ↦
    cfMat_seqG_one_add_mul_period hu₀ hv₀ h0 hper q
  have hlim_sub : ∀ a b,
      Filter.Tendsto (fun q ↦ cfMat (seqG u₀ v₀ Υ' hu₀ hv₀) (ns q) a b)
        Filter.atTop (nhds (Mlim a b)) := fun a b ↦ by
    simpa only [hcfMat_eq] using hf_lim a b
  have hN00_val : seriesVal (Nlim 0 0) = 0 := by
    have hsum_val : (4 : WithTop ℤ) ≤
        seriesVal ((∑ j ∈ Finset.Icc 1 s.length, gSeriesHMat u₀ v₀ s j) 0 0) := by
      rw [Matrix.sum_apply]
      refine le_seriesVal_finsetSum (Finset.Icc 1 s.length) fun j _ ↦ ?_
      exact (summable_gSeriesTerm hu₀ hv₀ hs_len_ge hs_even hs_last j 0 0).2.2
    have hm1_00 := (base_mat_props hu₀ hv₀).2.1
    have hlt : seriesVal (matM₁ m₀ w₀ 0 0) <
        seriesVal ((∑ j ∈ Finset.Icc 1 s.length, gSeriesHMat u₀ v₀ s j) 0 0) := by
      rw [hm1_00]; exact lt_of_lt_of_le (by decide : (0 : WithTop ℤ) < 4) hsum_val
    change seriesVal (matM₁ m₀ w₀ 0 0 +
      (∑ j ∈ Finset.Icc 1 s.length, gSeriesHMat u₀ v₀ s j) 0 0) = 0
    rw [seriesVal_add_eq_min_of_ne (ne_of_lt hlt), min_eq_left hlt.le, hm1_00]
  have hN00_ne : Nlim 0 0 ≠ 0 :=
    seriesVal_ne_top_iff.mp (hN00_val ▸ WithTop.coe_ne_top)
  have hM00_ne : Mlim 0 0 ≠ 0 := by
    rw [hMN, Matrix.smul_apply, smul_eq_mul]; exact mul_ne_zero hf_unit.ne_zero hN00_ne
  have hM01_ne : Mlim 0 1 ≠ 0 := by
    intro h0
    have hprod_lim :
        Filter.Tendsto
          (fun q ↦ cfConv (seqG u₀ v₀ Υ' hu₀ hv₀) (ns q) * cfMat (seqG u₀ v₀ Υ' hu₀ hv₀) (ns q) 0 1)
          Filter.atTop (nhds (cf (seqG u₀ v₀ Υ' hu₀ hv₀) * Mlim 0 1)) :=
      ((tendsto_cfConv (seqG u₀ v₀ Υ' hu₀ hv₀)).comp hns).mul (hlim_sub 0 1)
    have hprod_eq :
        (fun q ↦ cfConv (seqG u₀ v₀ Υ' hu₀ hv₀) (ns q) *
            cfMat (seqG u₀ v₀ Υ' hu₀ hv₀) (ns q) 0 1) =
          fun q ↦ cfMat (seqG u₀ v₀ Υ' hu₀ hv₀) (ns q) 0 0 := funext fun q ↦ by
      rw [cfConv_eq_cfMat_div, mul_assoc,
        Ring.inverse_mul_cancel _ (isUnit_cfMat_01 (seqG u₀ v₀ Υ' hu₀ hv₀) (ns q)), mul_one]
    rw [hprod_eq] at hprod_lim
    have heq := tendsto_nhds_unique hprod_lim (hlim_sub 0 0)
    rw [h0, mul_zero] at heq; exact hM00_ne heq.symm
  have hcf_ratio :
      toSeriesFrac (cf (seqG u₀ v₀ Υ' hu₀ hv₀)) =
        toSeriesFrac (Nlim 0 0) / toSeriesFrac (Nlim 0 1) := by
    rw [toSeriesFrac_cf_eq_div_of_tendsto_cfMat (seqG u₀ v₀ Υ' hu₀ hv₀) hns hM01_ne
        (hlim_sub 0 0) (hlim_sub 0 1), hMN, Matrix.smul_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul, RingHom.map_mul, RingHom.map_mul,
      mul_div_mul_left _ _ (mt toSeriesFrac_eq_zero_iff.mp hf_unit.ne_zero)]
  obtain ⟨hm1_rat, _, hd_rat, hr_rat, hrinv_rat, _, _, _, hlinv_rat, hc_rat, hc1inv_rat,
    hgbase_rat⟩ := inRat_base_pieces hu₀ hv₀ s
  obtain ⟨_, _, hr_u, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    base_scalars_props hu₀ hv₀
  obtain ⟨_, _, hl_u, _, _, _⟩ := scaleScalar_series_props hu₀ hv₀ s
  let K := FractionRing (MvPolynomial A (ZMod 2))
  let αs : (ZMod 2)⟦A →₀ ℤ⟧ :=
    if digitParity (s.take 1) then
      Ring.inverse (scaleScalar m₀ w₀ s) ^ 2
    else
      traceR m₀ w₀ ^ (2 ^ s.length - 1) * Ring.inverse (scaleScalar m₀ w₀ s) ^ 2
  have hlinv_u : IsUnit (Ring.inverse (scaleScalar m₀ w₀ s)) := by
    rcases hl_u with ⟨u, hu⟩; rw [← hu, Ring.inverse_unit]; exact u⁻¹.isUnit
  have hαs_unit : IsUnit αs := by
    dsimp only [αs]; split_ifs
    · exact hlinv_u.pow 2
    · exact (hr_u.pow _).mul (hlinv_u.pow 2)
  have hαs_rat : InRat αs := by
    dsimp only [αs]; split_ifs
    · exact inRat_pow hlinv_rat 2
    · exact inRat_mul (inRat_pow hr_rat _) (inRat_pow hlinv_rat 2)
  rcases hαs_rat with ⟨α, hα_eq⟩
  have hα_ne : α ≠ 0 := fun h0 ↦ hαs_unit.ne_zero <|
    toSeriesFrac_injective (by rw [← hα_eq, h0, map_zero, map_zero])
  have hγ_rat : InRat (gScalarTerm u₀ v₀ s 0) := by
    rw [gScalarTerm, Function.iterate_zero_apply, bigL_zero, Ring.inverse_one, one_pow, mul_one]
    exact inRat_mul hd_rat (inRat_pow hrinv_rat _)
  rcases hγ_rat with ⟨γ, hγ_eq⟩
  have hfrob :
      algebraMap K _ α * toSeriesFrac (gScalarH u₀ v₀ s) ^ (2 ^ k) +
        algebraMap K _ (1 : K) * toSeriesFrac (gScalarH u₀ v₀ s) + algebraMap K _ γ = 0 := by
    have hfrob0 := gScalarH_frobenius_eq hu₀ hv₀ hs_len_ge hs_even hs_last
    rw [algebraMap_ratSeriesFrac_eq, algebraMap_ratSeriesFrac_eq, algebraMap_ratSeriesFrac_eq,
      hα_eq, hγ_eq, map_one, one_mul, mul_comm (toSeriesFrac αs), ← hs_len,
      ← RingHom.map_pow, ← RingHom.map_mul, ← RingHom.map_add, ← RingHom.map_add]
    change toSeriesFrac (gScalarH u₀ v₀ s ^ 2 ^ s.length * αs + gScalarH u₀ v₀ s +
      gScalarTerm u₀ v₀ s 0) = 0
    have hfrob0' : gScalarH u₀ v₀ s ^ 2 ^ s.length * αs + gScalarH u₀ v₀ s +
        gScalarTerm u₀ v₀ s 0 = 0 := hfrob0
    rw [hfrob0', map_zero]
  rcases hm1_rat 0 0 with ⟨w00, hw00⟩
  rcases hm1_rat 0 1 with ⟨w01, hw01⟩
  let Cmat : ℕ → Matrix (Fin 2) (Fin 2) ((ZMod 2)⟦A →₀ ℤ⟧) := fun j ↦
    gBaseMat u₀ v₀ s ^ (2 ^ (j - 1)) * (coeffC m₀ w₀ s j * c₁Inv m₀ w₀ s ^ (2 ^ (j - 1)))
  have hc_mem : ∀ j a b, InRat (Cmat j a b) := fun j a b ↦
    inRat_matMul (inRat_matPow hgbase_rat _)
      (inRat_matMul (hc_rat j) (inRat_matPow hc1inv_rat _)) a b
  choose c00 hc00 using fun j ↦ hc_mem j 0 0
  choose c01 hc01 using fun j ↦ hc_mem j 0 1
  let P : Polynomial K :=
    Polynomial.C w00 +
      ∑ j ∈ Finset.Icc 1 s.length, Polynomial.C (c00 j) * Polynomial.X ^ (2 ^ (j - 1))
  let Q : Polynomial K :=
    Polynomial.C w01 +
      ∑ j ∈ Finset.Icc 1 s.length, Polynomial.C (c01 j) * Polynomial.X ^ (2 ^ (j - 1))
  have htsf_sum : ∀ (T : Finset ℕ) (g : ℕ → (ZMod 2)⟦A →₀ ℤ⟧),
      toSeriesFrac (∑ j ∈ T, g j) = ∑ j ∈ T, toSeriesFrac (g j) := fun T g ↦ by
    classical
    induction T using Finset.induction_on with
    | empty => rw [Finset.sum_empty, RingHom.map_zero, Finset.sum_empty]
    | insert x T hx ih => simp only [Finset.sum_insert hx, RingHom.map_add, ih]
  have hP_eval :
      Polynomial.aeval (toSeriesFrac (gScalarH u₀ v₀ s)) P = toSeriesFrac (Nlim 0 0) := by
    dsimp only [P, Nlim]
    rw [map_add, Polynomial.aeval_C, algebraMap_ratSeriesFrac_eq, hw00, map_sum,
      Matrix.add_apply, Matrix.sum_apply, RingHom.map_add, htsf_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, algebraMap_ratSeriesFrac_eq,
      hc00 j, gSeriesHMat_eq_pow_mul hu₀ hv₀ hs_len_ge hs_even hs_last hj1 hj2,
      Matrix.smul_apply, smul_eq_mul, RingHom.map_mul, RingHom.map_pow,
      mul_comm (toSeriesFrac (Cmat j 0 0))]
  have hQ_eval :
      Polynomial.aeval (toSeriesFrac (gScalarH u₀ v₀ s)) Q = toSeriesFrac (Nlim 0 1) := by
    dsimp only [Q, Nlim]
    rw [map_add, Polynomial.aeval_C, algebraMap_ratSeriesFrac_eq, hw01, map_sum,
      Matrix.add_apply, Matrix.sum_apply, RingHom.map_add, htsf_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, algebraMap_ratSeriesFrac_eq,
      hc01 j, gSeriesHMat_eq_pow_mul hu₀ hv₀ hs_len_ge hs_even hs_last hj1 hj2,
      Matrix.smul_apply, smul_eq_mul, RingHom.map_mul, RingHom.map_pow,
      mul_comm (toSeriesFrac (Cmat j 0 1))]
  obtain ⟨halg, hdeg⟩ :=
    isAlgebraic_and_natDegree_minpoly_div_le_of_frobenius hα_ne hk hfrob P Q
  rw [hP_eval, hQ_eval, ← hcf_ratio] at halg hdeg
  exact ⟨halg, hdeg⟩

/-- If $\mathbf{u} = \mathcal{G}(u_0, v_0, \Upsilon)$ is generated by nonempty finite words
$u_0, v_0$ over a finite alphabet $A$ and a $k$-periodic control sequence $\Upsilon$ ($k > 0$)
containing an even number of `true` values per period, then $\mathrm{CF}(\mathbf{u})$ is
algebraic over $\mathbb{F}_2(A)$ of minimal-polynomial degree at most $2^k$. -/
theorem isAlgebraic_cf_seqG {A : Type*} [Finite A] {u₀ v₀ : List A} (hu₀ : u₀ ≠ [])
    (hv₀ : v₀ ≠ []) {Υ : ℕ → Bool} {k : ℕ} (hk : 0 < k) (hper : Function.Periodic Υ k)
    (heven : Even ((Finset.range k).filter (fun i ↦ Υ i)).card) :
    IsAlgebraic (FractionRing (MvPolynomial A (ZMod 2)))
        (toSeriesFrac (cf (seqG u₀ v₀ Υ hu₀ hv₀))) ∧
      (minpoly (FractionRing (MvPolynomial A (ZMod 2)))
        (toSeriesFrac (cf (seqG u₀ v₀ Υ hu₀ hv₀)))).natDegree ≤ 2 ^ k := by
  rcases seqG_eq_all_false_or_exists_shift_true hu₀ hv₀ hk hper heven with
    ⟨hΥ, _⟩ | ⟨m, _, h0, hper', _, hseq, _, hs_last, hs_count, _⟩
  · have hper_u : ∀ n, seqG u₀ v₀ Υ hu₀ hv₀ (n + u₀.length) = seqG u₀ v₀ Υ hu₀ hv₀ n :=
      periodic_seqG_of_forall_false hu₀ hv₀ hΥ
    obtain ⟨halg, hdeg⟩ := isAlgebraic_cf_of_periodic (List.length_pos_iff.mpr hu₀) hper_u
    have h2 : 2 ≤ 2 ^ k := by
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
      simpa using this
    exact ⟨halg, hdeg.trans h2⟩
  · rw [hseq]
    exact isAlgebraic_cf_seqG_of_head_true (wordGU_ne_nil Υ hu₀ hv₀ m)
      (wordGV_ne_nil Υ hu₀ hv₀ m) hk h0 hper'
      ((digitParity_eq_false_iff_even_count _).mpr hs_count) hs_last

/-- Family-membership algebraicity bound: every sequence in $\mathcal{G}$ whose periodic control
$\Upsilon$ has period $k > 0$ with an even number of `true` entries per period defines an algebraic
continued fraction over $\mathbb{F}_2(A)$ of degree at most $2^k$. -/
theorem isAlgebraic_cf_of_mem_familyG_even {A : Type*} [Finite A] {u : ℕ → A}
    (hu : ∃ (u₀ v₀ : List A) (hu₀ : u₀ ≠ []) (hv₀ : v₀ ≠ []) (Υ : ℕ → Bool) (k : ℕ),
      0 < k ∧ Function.Periodic Υ k ∧ Even ((Finset.range k).filter (fun i ↦ Υ i)).card ∧
        u = seqG u₀ v₀ Υ hu₀ hv₀) :
    ∃ k : ℕ, 0 < k ∧
      IsAlgebraic (FractionRing (MvPolynomial A (ZMod 2))) (toSeriesFrac (cf u)) ∧
      (minpoly (FractionRing (MvPolynomial A (ZMod 2))) (toSeriesFrac (cf u))).natDegree ≤
        2 ^ k := by
  rcases hu with ⟨u₀, v₀, hu₀, hv₀, Υ, k, hk, hper, heven, rfl⟩
  exact ⟨k, hk, isAlgebraic_cf_seqG hu₀ hv₀ hk hper heven⟩

/-- Iterated prefix-sum algebraicity: for every binary sequence $\mathcal{P}(W_0, \varepsilon)$
with $n$-periodic $\varepsilon$ ($n > 0$) and every $k \ge 1$,
$\mathrm{CF}(\sigma^k(\mathcal{P}(W_0, \varepsilon)))$ is algebraic over
$\mathbb{F}_2(\mathbb{F}_2)$ of degree at most $2^n$. -/
theorem isAlgebraic_cf_iterate_sigmaSeq_seqP (W₀ : List (ZMod 2)) {ε : ℕ → ZMod 2} {n : ℕ}
    (hn : 0 < n) (hper : Function.Periodic ε n) {k : ℕ} (hk : 1 ≤ k) :
    IsAlgebraic (FractionRing (MvPolynomial (ZMod 2) (ZMod 2)))
        (toSeriesFrac (cf ((sigmaSeq^[k]) (seqP W₀ ε)))) ∧
      (minpoly (FractionRing (MvPolynomial (ZMod 2) (ZMod 2)))
        (toSeriesFrac (cf ((sigmaSeq^[k]) (seqP W₀ ε))))).natDegree ≤ 2 ^ n := by
  rcases exists_seqG_eq_iterate_sigmaSeq_seqP W₀ hper hk with
    ⟨u₀, v₀, hu₀, hv₀, Υ, hperΥ, hevenΥ, heq⟩
  rw [heq]
  exact isAlgebraic_cf_seqG hu₀ hv₀ hn hperΥ hevenΥ

/-- Alphabet-embedding form of iterated prefix-sum algebraicity: mapping the binary symbols of
$\sigma^k(\mathcal{P}(W_0, \varepsilon))$ into any finite alphabet $A$ via $f : \mathbb{F}_2 \to A$
produces a continued fraction over $\mathbb{F}_2(A)$ that is algebraic of degree at most $2^n$. -/
theorem isAlgebraic_cf_map_iterate_sigmaSeq_seqP {A : Type*} [Finite A] (f : ZMod 2 → A)
    (W₀ : List (ZMod 2)) {ε : ℕ → ZMod 2} {n : ℕ} (hn : 0 < n) (hper : Function.Periodic ε n)
    {k : ℕ} (hk : 1 ≤ k) :
    IsAlgebraic (FractionRing (MvPolynomial A (ZMod 2)))
        (toSeriesFrac (cf (f ∘ (sigmaSeq^[k]) (seqP W₀ ε)))) ∧
      (minpoly (FractionRing (MvPolynomial A (ZMod 2)))
        (toSeriesFrac (cf (f ∘ (sigmaSeq^[k]) (seqP W₀ ε))))).natDegree ≤ 2 ^ n := by
  rcases exists_seqG_eq_iterate_sigmaSeq_seqP W₀ hper hk with
    ⟨u₀, v₀, hu₀, hv₀, Υ, hperΥ, hevenΥ, heq⟩
  rw [heq, comp_seqG f Υ hu₀ hv₀]
  exact isAlgebraic_cf_seqG (by simp [hu₀]) (by simp [hv₀]) hn hperΥ hevenΥ

/-- Ultimately periodic extension of iterated prefix-sum algebraicity: if $\varepsilon$ is periodic
of period $n > 0$ from index $m$ onward, absorbing the prefix into $W_m$ yields algebraicity of
degree at most $2^n$ for $\mathrm{CF}(\sigma^k(\mathcal{P}(W_0, \varepsilon)))$. -/
theorem isAlgebraic_cf_iterate_sigmaSeq_seqP_of_eventuallyPeriodic (W₀ : List (ZMod 2))
    {ε : ℕ → ZMod 2} {m n : ℕ} (hn : 0 < n) (hper : ∀ j ≥ m, ε (j + n) = ε j) {k : ℕ}
    (hk : 1 ≤ k) :
    IsAlgebraic (FractionRing (MvPolynomial (ZMod 2) (ZMod 2)))
        (toSeriesFrac (cf ((sigmaSeq^[k]) (seqP W₀ ε)))) ∧
      (minpoly (FractionRing (MvPolynomial (ZMod 2) (ZMod 2)))
        (toSeriesFrac (cf ((sigmaSeq^[k]) (seqP W₀ ε))))).natDegree ≤ 2 ^ n := by
  have hper' : Function.Periodic (fun j ↦ ε (m + j)) n := fun j ↦ by
    dsimp only; rw [← Nat.add_assoc]; exact hper (m + j) (Nat.le_add_right m j)
  simpa only [seqP_shift W₀ ε m] using
    isAlgebraic_cf_iterate_sigmaSeq_seqP (wordP W₀ ε m) hn hper' hk

/-- Family-membership formulation of iterated prefix-sum algebraicity: for every binary sequence
$\mathbf{u} \in \mathcal{P}$ and $k \ge 1$, $\mathrm{CF}(\sigma^k(\mathbf{u}))$ is algebraic
over $\mathbb{F}_2(\mathbb{F}_2)$ of degree at most $2^n$ for the defining period $n$ of
$\mathbf{u}$. -/
theorem isAlgebraic_cf_iterate_sigmaSeq_of_mem_familyP {u : ℕ → ZMod 2} (hu : u ∈ familyP (ZMod 2))
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ n : ℕ, 0 < n ∧
      IsAlgebraic (FractionRing (MvPolynomial (ZMod 2) (ZMod 2)))
        (toSeriesFrac (cf ((sigmaSeq^[k]) u))) ∧
      (minpoly (FractionRing (MvPolynomial (ZMod 2) (ZMod 2)))
        (toSeriesFrac (cf ((sigmaSeq^[k]) u)))).natDegree ≤ 2 ^ n := by
  rw [mem_familyP] at hu
  rcases hu with ⟨W₀, ε, n, hn, hper, rfl⟩
  exact ⟨n, hn, isAlgebraic_cf_iterate_sigmaSeq_seqP W₀ hn hper hk⟩

end Algebraicity

end Papers.arxiv_2301_09958
