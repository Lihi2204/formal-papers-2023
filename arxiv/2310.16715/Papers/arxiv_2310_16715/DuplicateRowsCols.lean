module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caelan Atamanchuk, Luc Devroye, Massimo
   Vicenzo, "An Algorithm to Recover Shredded Random Matrices", arXiv:2310.16715,
   https://arxiv.org/abs/2310.16715, DOI: https://doi.org/10.1137/23m1615784. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_16715.RandomMatrixMeasure

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Duplicate Rows and Columns in Bernoulli Random Binary Matrices

Exact collision probability for two distinct rows (`measureReal_rowVec_eq_rowVec`), finite-`n`
exponential upper bounds on the probability that an `n × n` i.i.d. `Ber(p)` binary matrix has
two equal rows or two equal columns, and asymptotic vanishing for
`(1 + ε) log n / n ≤ p n ≤ 1 / 2`, following Atamanchuk, Devroye, and Vicenzo (*"An Algorithm
to Recover Shredded Random Matrices"*, `arXiv:2310.16715`).

## Main declarations

* `Papers.arxiv_2310_16715.measureReal_rowVec_eq_rowVec`: exact probability
  `(p ^ 2 + (1 - p) ^ 2) ^ n` that two distinct rows coincide.
* `Papers.arxiv_2310_16715.measureReal_not_injective_rowVec_or_colVec_le_exp_sub`: sharp
  finite-`n` exponential upper bound `n (n - 1) exp(-2 n p (1 - p))`.
* `Papers.arxiv_2310_16715.measureReal_not_injective_rowVec_or_colVec_le`: explicit
  finite-`n` upper bound `n (n - 1) exp(-2 n p + 4 n p ^ 2)`.
* `Papers.arxiv_2310_16715.tendsto_measureReal_duplicate_rows_or_cols`: asymptotic vanishing
  of duplicate rows or columns for `(1 + ε) log n / n ≤ p n ≤ 1 / 2`.
* `Papers.arxiv_2310_16715.duplicate_line714_bound_at_half`,
  `Papers.arxiv_2310_16715.tendsto_duplicate_line714_bound_half_atTop`: witness that the
  displayed `exp(-2 n p + 4 n p ^ 2)` bound evaluates to `(n.choose 2 : ℝ)` and diverges to `+∞`
  at `p = 1 / 2`.

## Source correspondence

* `main.tex` (`arXiv:2310.16715`):
  * Lemma `\label{duplicate}` (Section 4, lines 544–546; proof in Section 6, lines 705–717):
    `measureReal_rowVec_eq_rowVec`, `measureReal_not_injective_rowVec_or_colVec_le_exp_sub`,
    `measureReal_not_injective_rowVec_or_colVec_le`,
    `tendsto_measureReal_duplicate_rows_or_cols`.

## Formalization Notes

* Section 6 (proof of Lemma `\label{duplicate}`, line 714) writes the upper bound
  `\binom{n}{2} e^{-2 n p + 4 n p^2} \to 0` as `n \to \infty`, which fails at `p = 1 / 2` where
  `-2 n p + 4 n p^2 = 0` and the displayed bound equals `\binom{n}{2} \to +\infty`
  (`duplicate_line714_bound_at_half`, `tendsto_duplicate_line714_bound_half_atTop`). Using the
  sharper bound `e^{-2 n p (1 - p)}` (`measureReal_not_injective_rowVec_or_colVec_le_exp_sub`),
  Lemma `\label{duplicate}` (`tendsto_measureReal_duplicate_rows_or_cols`) holds as stated for
  all `(1 + ε) log n / n ≤ p ≤ 1 / 2`.
-/

public section

namespace Papers.arxiv_2310_16715

open MeasureTheory ProbabilityTheory
open scoped unitInterval

/-! ### Duplicate rows and columns -/

section DuplicateRowsCols

private lemma measureReal_entry_eq_const (n : ℕ) (p : unitInterval) (i c : Fin n) (a : Fin 2) :
    (bernoulliMatrixMeasure n p).real {M : Matrix (Fin n) (Fin n) (Fin 2) | M i c = a} =
      if a = 1 then (p : ℝ) else 1 - (p : ℝ) := by
  have hlaw := hasLaw_entry_bernoulliMatrixMeasure n p i c
  rw [show {M : Matrix (Fin n) (Fin n) (Fin 2) | M i c = a} =
      (fun M : Matrix (Fin n) (Fin n) (Fin 2) ↦ M i c) ⁻¹' {a} from rfl,
    ← map_measureReal_apply .of_discrete .of_discrete, hlaw.map_eq]
  fin_cases a
  · simp [bernoulliMeasure_real_apply_of_notMem_of_mem]
  · simp [bernoulliMeasure_real_apply_of_mem_of_notMem]

private lemma measureReal_entry_eq_entry (n : ℕ) (p : unitInterval) {i j : Fin n} (hij : i ≠ j)
    (c : Fin n) :
    (bernoulliMatrixMeasure n p).real
        {M : Matrix (Fin n) (Fin n) (Fin 2) | M i c = M j c} =
      (p : ℝ) ^ 2 + (1 - (p : ℝ)) ^ 2 := by
  have hindep := (iIndepFun_entry_bernoulliMatrixMeasure n p).indepFun
    (show (i, c) ≠ (j, c) from fun h ↦ hij (congrArg Prod.fst h))
  have hpair : ∀ a : Fin 2,
      (bernoulliMatrixMeasure n p).real
          ({M : Matrix (Fin n) (Fin n) (Fin 2) | M i c = a} ∩ {M | M j c = a}) =
        (if a = 1 then (p : ℝ) else 1 - (p : ℝ)) ^ 2 := fun a ↦ by
    have hmul := hindep.measure_inter_preimage_eq_mul ({a} : Set (Fin 2)) ({a} : Set (Fin 2))
      .of_discrete .of_discrete
    have hreal : (bernoulliMatrixMeasure n p).real
        ({M : Matrix (Fin n) (Fin n) (Fin 2) | M i c = a} ∩ {M | M j c = a}) =
        (bernoulliMatrixMeasure n p).real {M | M i c = a} *
          (bernoulliMatrixMeasure n p).real {M | M j c = a} := by
      simpa [measureReal_def, Set.preimage, ENNReal.toReal_mul] using congrArg ENNReal.toReal hmul
    rw [hreal, measureReal_entry_eq_const, measureReal_entry_eq_const, sq]
  have hdecomp : {M : Matrix (Fin n) (Fin n) (Fin 2) | M i c = M j c} =
      ({M | M i c = 1} ∩ {M | M j c = 1}) ∪ ({M | M i c = 0} ∩ {M | M j c = 0}) := by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
    generalize M i c = a
    generalize M j c = b
    fin_cases a <;> fin_cases b <;> simp
  have hdisj : Disjoint ({M : Matrix (Fin n) (Fin n) (Fin 2) | M i c = 1} ∩ {M | M j c = 1})
      ({M | M i c = 0} ∩ {M | M j c = 0}) :=
    Set.disjoint_left.mpr fun _ h1 h0 ↦ absurd (h1.1.symm.trans h0.1) (by decide)
  rw [hdecomp, measureReal_union hdisj .of_discrete, hpair 1, hpair 0]
  simp

/-- Two distinct rows `i ≠ j` of a random binary matrix coincide with exact probability
`(p ^ 2 + (1 - p) ^ 2) ^ n`. -/
theorem measureReal_rowVec_eq_rowVec (n : ℕ) (p : unitInterval) {i j : Fin n} (hij : i ≠ j) :
    (bernoulliMatrixMeasure n p).real
        {M : Matrix (Fin n) (Fin n) (Fin 2) | rowVec M i = rowVec M j} =
      ((p : ℝ) ^ 2 + (1 - (p : ℝ)) ^ 2) ^ n := by
  have heq : {M : Matrix (Fin n) (Fin n) (Fin 2) | rowVec M i = rowVec M j} =
      ⋂ c ∈ (Finset.univ : Finset (Fin n)),
        (fun M : Matrix (Fin n) (Fin n) (Fin 2) ↦ colVec M c) ⁻¹'
          {col : Fin n → Fin 2 | col i = col j} := by
    ext M
    simp [funext_iff, rowVec_apply, colVec_apply]
  rw [heq, measureReal_def,
    (iIndepFun_colVec_bernoulliMatrixMeasure n p).measure_inter_preimage_eq_mul
      Finset.univ (fun _ _ ↦ .of_discrete), ENNReal.toReal_prod,
    Finset.prod_congr rfl fun c _ ↦ by
      simpa [measureReal_def, Set.preimage, colVec_apply] using
        measureReal_entry_eq_entry n p hij c]
  simp

private lemma measureReal_not_injective_rowVec_or_colVec_le_pow (n : ℕ) (p : unitInterval) :
    (bernoulliMatrixMeasure n p).real
        {M : Matrix (Fin n) (Fin n) (Fin 2) |
          ¬ Function.Injective (rowVec M) ∨ ¬ Function.Injective (colVec M)} ≤
      (n : ℝ) * ((n : ℝ) - 1) * ((p : ℝ) ^ 2 + (1 - (p : ℝ)) ^ 2) ^ n := by
  by_cases hn : n ≤ 1
  · have hempty : {M : Matrix (Fin n) (Fin n) (Fin 2) |
        ¬ Function.Injective (rowVec M) ∨ ¬ Function.Injective (colVec M)} = ∅ := by
      ext M
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_or, not_not]
      exact ⟨fun i j _ ↦ Fin.ext (by omega), fun i j _ ↦ Fin.ext (by omega)⟩
    have hcoeff : (n : ℝ) * ((n : ℝ) - 1) = 0 := by interval_cases n <;> norm_num
    rw [hempty, measureReal_empty, hcoeff, zero_mul]
  · let pairs : Finset (Fin n × Fin n) := Finset.univ.filter fun ij ↦ ij.1 < ij.2
    have hrow_sub :
        {M : Matrix (Fin n) (Fin n) (Fin 2) | ¬ Function.Injective (rowVec M)} ⊆
          ⋃ ij ∈ pairs, {M | rowVec M ij.1 = rowVec M ij.2} := by
      intro M hM
      simp only [Set.mem_ofPred_eq, Function.Injective, not_forall] at hM
      rcases hM with ⟨i, j, heq, hne⟩
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, pairs, Finset.mem_filter, Finset.mem_univ,
        true_and]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨(i, j), hlt, heq⟩
      · exact ⟨(j, i), hgt, heq.symm⟩
    have hrow_le : (bernoulliMatrixMeasure n p).real {M | ¬ Function.Injective (rowVec M)} ≤
        (pairs.card : ℝ) * ((p : ℝ) ^ 2 + (1 - (p : ℝ)) ^ 2) ^ n := by
      calc (bernoulliMatrixMeasure n p).real {M | ¬ Function.Injective (rowVec M)}
          ≤ (bernoulliMatrixMeasure n p).real
              (⋃ ij ∈ pairs, {M | rowVec M ij.1 = rowVec M ij.2}) :=
            measureReal_mono hrow_sub (measure_ne_top _ _)
        _ ≤ ∑ ij ∈ pairs, (bernoulliMatrixMeasure n p).real
              {M | rowVec M ij.1 = rowVec M ij.2} :=
            measureReal_biUnion_finset_le pairs _
        _ = (pairs.card : ℝ) * ((p : ℝ) ^ 2 + (1 - (p : ℝ)) ^ 2) ^ n := by
            rw [Finset.sum_congr rfl fun ij hij ↦
              measureReal_rowVec_eq_rowVec n p (ne_of_lt (Finset.mem_filter.mp hij).2),
              Finset.sum_const, nsmul_eq_mul]
    have hcol_eq : (bernoulliMatrixMeasure n p).real {M | ¬ Function.Injective (colVec M)} =
        (bernoulliMatrixMeasure n p).real {M | ¬ Function.Injective (rowVec M)} := by
      have hpre : Matrix.transpose ⁻¹' {M : Matrix (Fin n) (Fin n) (Fin 2) |
          ¬ Function.Injective (rowVec M)} =
          {M | ¬ Function.Injective (colVec M)} := by
        ext M
        have htr : rowVec M.transpose = colVec M := funext fun i ↦ rowVec_transpose M i
        simp [htr]
      rw [← hpre, ← map_measureReal_apply .of_discrete .of_discrete,
        map_transpose_bernoulliMatrixMeasure]
    have hcard : 2 * pairs.card = n * (n - 1) := by
      let pairs' : Finset (Fin n × Fin n) := Finset.univ.filter fun ij ↦ ij.2 < ij.1
      have hdisj : Disjoint pairs pairs' := Finset.disjoint_left.mpr fun _ h1 h2 ↦
        lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hswap : pairs'.card = pairs.card := Finset.card_bij (fun ij _ ↦ (ij.2, ij.1))
        (fun _ h ↦ by simpa [pairs, pairs'] using h)
        (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun ij h ↦ ⟨(ij.2, ij.1), by simpa [pairs, pairs'] using h, rfl⟩)
      have hoff : pairs ∪ pairs' = (Finset.univ : Finset (Fin n)).offDiag := by
        ext ⟨i, j⟩
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, pairs, pairs',
          Finset.mem_offDiag, ne_iff_lt_or_gt]
      have hoff_card : (pairs ∪ pairs').card = n * n - n := by
        rw [hoff, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
      rw [Finset.card_union_of_disjoint hdisj, hswap] at hoff_card
      have hnn : n * (n - 1) = n * n - n := by
        cases n with | zero => simp | succ m => simp [Nat.mul_succ]
      omega
    have hcardR : 2 * (pairs.card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      have h := congrArg (Nat.cast (R := ℝ)) hcard
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)] at h
      simpa using h
    calc (bernoulliMatrixMeasure n p).real
            {M | ¬ Function.Injective (rowVec M) ∨ ¬ Function.Injective (colVec M)}
        ≤ (bernoulliMatrixMeasure n p).real {M | ¬ Function.Injective (rowVec M)} +
            (bernoulliMatrixMeasure n p).real {M | ¬ Function.Injective (colVec M)} :=
          measureReal_union_le {M | ¬ Function.Injective (rowVec M)}
            {M | ¬ Function.Injective (colVec M)}
      _ = 2 * (bernoulliMatrixMeasure n p).real {M | ¬ Function.Injective (rowVec M)} := by
          rw [hcol_eq]
          ring
      _ ≤ 2 * ((pairs.card : ℝ) * ((p : ℝ) ^ 2 + (1 - (p : ℝ)) ^ 2) ^ n) := by gcongr
      _ = (n : ℝ) * ((n : ℝ) - 1) * ((p : ℝ) ^ 2 + (1 - (p : ℝ)) ^ 2) ^ n := by
          rw [← mul_assoc, hcardR]

private lemma nat_mul_sub_one_nonneg (n : ℕ) : (0 : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) := by
  rcases n with _ | m
  · norm_num
  · have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    push_cast
    nlinarith

/-- Sharp finite-`n` exponential upper bound on the probability that a random binary matrix has
two identical rows or two identical columns. -/
theorem measureReal_not_injective_rowVec_or_colVec_le_exp_sub (n : ℕ) (p : unitInterval) :
    (bernoulliMatrixMeasure n p).real
        {M : Matrix (Fin n) (Fin n) (Fin 2) |
          ¬ Function.Injective (rowVec M) ∨ ¬ Function.Injective (colVec M)} ≤
      (n : ℝ) * ((n : ℝ) - 1) * Real.exp (-2 * (n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) := by
  have h1 : (p : ℝ) ^ 2 + (1 - (p : ℝ)) ^ 2 ≤ Real.exp (-2 * (p : ℝ) * (1 - (p : ℝ))) := by
    linarith [Real.add_one_le_exp (-2 * (p : ℝ) * (1 - (p : ℝ)))]
  have hpow : ((p : ℝ) ^ 2 + (1 - (p : ℝ)) ^ 2) ^ n ≤
      Real.exp (-2 * (n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) := by
    calc ((p : ℝ) ^ 2 + (1 - (p : ℝ)) ^ 2) ^ n
        ≤ (Real.exp (-2 * (p : ℝ) * (1 - (p : ℝ)))) ^ n := by gcongr
      _ = Real.exp (-2 * (n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) := by
          rw [← Real.exp_nat_mul]
          ring_nf
  exact (measureReal_not_injective_rowVec_or_colVec_le_pow n p).trans
    (mul_le_mul_of_nonneg_left hpow (nat_mul_sub_one_nonneg n))

/-- Explicit finite-`n` upper bound `n (n - 1) exp(-2 n p + 4 n p^2)` on the probability that a
random binary matrix has duplicate rows or duplicate columns. -/
theorem measureReal_not_injective_rowVec_or_colVec_le (n : ℕ) (p : unitInterval) :
    (bernoulliMatrixMeasure n p).real
        {M : Matrix (Fin n) (Fin n) (Fin 2) |
          ¬ Function.Injective (rowVec M) ∨ ¬ Function.Injective (colVec M)} ≤
      (n : ℝ) * ((n : ℝ) - 1) *
        Real.exp (-2 * (n : ℝ) * (p : ℝ) + 4 * (n : ℝ) * (p : ℝ) ^ 2) := by
  have hexp : -2 * (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ≤
      -2 * (n : ℝ) * (p : ℝ) + 4 * (n : ℝ) * (p : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (p : ℝ), Nat.cast_nonneg (α := ℝ) n]
  exact (measureReal_not_injective_rowVec_or_colVec_le_exp_sub n p).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (nat_mul_sub_one_nonneg n))

/-- Asymptotic vanishing of duplicate rows or columns: whenever `ε > 0` and eventually
`(1 + ε) log n / n ≤ p n ≤ 1 / 2`, the probability that a random `n × n` binary matrix has at
least two equal rows or two equal columns tends to `0`. -/
theorem tendsto_measureReal_duplicate_rows_or_cols {ε : ℝ} (hε : 0 < ε) (p : ℕ → unitInterval)
    (hp_low : ∀ᶠ n : ℕ in Filter.atTop, (1 + ε) * Real.log (n : ℝ) / (n : ℝ) ≤ (p n : ℝ))
    (hp_high : ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) ≤ 1 / 2) :
    Filter.Tendsto
      (fun n ↦ (bernoulliMatrixMeasure n (p n)).real
        {M : Matrix (Fin n) (Fin n) (Fin 2) |
          ¬ Function.Injective (rowVec M) ∨ ¬ Function.Injective (colVec M)})
      Filter.atTop (nhds 0) := by
  let δ : ℝ := min (1 / 4) (ε / (4 * (1 + ε)))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have ht1 : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (-(3 / 2 * ε)))) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (show (0 : ℝ) < 3 / 2 * ε by positivity)).comp
      tendsto_natCast_atTop_atTop
  have ht2 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * Real.exp (-δ * (n : ℝ)))
      Filter.atTop (nhds 0) := by
    have hmul := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (Filter.Tendsto.const_mul_atTop hδ Filter.tendsto_id)
    have hscale : Filter.Tendsto (fun x : ℝ ↦ (δ ^ 2)⁻¹ * ((δ * x) ^ 2 * Real.exp (-(δ * x))))
        Filter.atTop (nhds 0) := by simpa using hmul.const_mul (δ ^ 2)⁻¹
    have hEq : (fun n : ℕ ↦ (n : ℝ) ^ 2 * Real.exp (-δ * (n : ℝ))) =
        (fun x : ℝ ↦ (δ ^ 2)⁻¹ * ((δ * x) ^ 2 * Real.exp (-(δ * x)))) ∘ (Nat.cast : ℕ → ℝ) := by
      funext n
      simp only [Function.comp_apply]
      field_simp [hδ.ne']
    rw [hEq]
    exact hscale.comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ht1.max ht2) (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hp_low, hp_high, Filter.eventually_ge_atTop 2] with n hlow hhigh hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hstep : (bernoulliMatrixMeasure n (p n)).real
      {M | ¬ Function.Injective (rowVec M) ∨ ¬ Function.Injective (colVec M)} ≤
      (n : ℝ) ^ 2 * Real.exp (-2 * (n : ℝ) * (p n : ℝ) * (1 - (p n : ℝ))) :=
    (measureReal_not_injective_rowVec_or_colVec_le_exp_sub n (p n)).trans
      (mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le)
  by_cases hpd : (p n : ℝ) ≤ δ
  · refine hstep.trans (le_trans ?_ (le_max_left _ _))
    have h1mp : 1 - ε / (4 * (1 + ε)) ≤ 1 - (p n : ℝ) := by
      linarith [min_le_right (1 / 4) (ε / (4 * (1 + ε)))]
    have hnp : (1 + ε) * Real.log (n : ℝ) ≤ (n : ℝ) * (p n : ℝ) := by
      rw [div_le_iff₀ hn_pos] at hlow
      linarith
    have hident : 2 * (1 + ε) * (1 - ε / (4 * (1 + ε))) = 2 + 3 / 2 * ε := by
      have hne : (1 + ε : ℝ) ≠ 0 := by positivity
      field_simp [hne]
      ring
    have h1mp_pos : 0 ≤ 1 - ε / (4 * (1 + ε)) := by
      have : ε / (4 * (1 + ε)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    have hprod : (2 + 3 / 2 * ε) * Real.log (n : ℝ) ≤
        2 * (n : ℝ) * (p n : ℝ) * (1 - (p n : ℝ)) := by
      calc (2 + 3 / 2 * ε) * Real.log (n : ℝ)
          = 2 * ((1 + ε) * Real.log (n : ℝ)) * (1 - ε / (4 * (1 + ε))) := by rw [← hident]; ring
        _ ≤ 2 * ((n : ℝ) * (p n : ℝ)) * (1 - (p n : ℝ)) :=
            mul_le_mul (by linarith) h1mp h1mp_pos (by nlinarith [hlog_pos])
        _ = 2 * (n : ℝ) * (p n : ℝ) * (1 - (p n : ℝ)) := by ring
    calc (n : ℝ) ^ 2 * Real.exp (-2 * (n : ℝ) * (p n : ℝ) * (1 - (p n : ℝ)))
        ≤ (n : ℝ) ^ 2 * Real.exp (-(2 + 3 / 2 * ε) * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (sq_nonneg _)
      _ = (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-(2 + 3 / 2 * ε)) := by
          rw [Real.rpow_two, Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ))]
      _ = (n : ℝ) ^ (-(3 / 2 * ε)) := by rw [← Real.rpow_add hn_pos]; ring_nf
  · refine hstep.trans (le_trans ?_ (le_max_right _ _))
    have h2p : δ ≤ 2 * (p n : ℝ) * (1 - (p n : ℝ)) := by nlinarith [lt_of_not_ge hpd]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (sq_nonneg _)

/-- At `p = 1 / 2`, the displayed upper bound `(n.choose 2 : ℝ) * exp(-2 n p + 4 n p^2)`
simplifies to `(n.choose 2 : ℝ)`. -/
theorem duplicate_line714_bound_at_half (n : ℕ) :
    (n.choose 2 : ℝ) * Real.exp (-2 * (n : ℝ) * (1 / 2) + 4 * (n : ℝ) * (1 / 2) ^ 2) =
      (n.choose 2 : ℝ) := by
  have hexp : -2 * (n : ℝ) * (1 / 2 : ℝ) + 4 * (n : ℝ) * (1 / 2 : ℝ) ^ 2 = 0 := by ring
  rw [hexp, Real.exp_zero, mul_one]

/-- At `p = 1 / 2`, the displayed upper bound `(n.choose 2 : ℝ) * exp(-2 n p + 4 n p^2)` diverges
to `+∞` as `n → ∞` rather than tending to `0`. -/
theorem tendsto_duplicate_line714_bound_half_atTop :
    Filter.Tendsto
      (fun n : ℕ ↦
        (n.choose 2 : ℝ) * Real.exp (-2 * (n : ℝ) * (1 / 2) + 4 * (n : ℝ) * (1 / 2) ^ 2))
      Filter.atTop Filter.atTop := by
  simp_rw [duplicate_line714_bound_at_half]
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn
  have hnat : n ≤ n.choose 2 := by
    rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by decide)]
    exact Nat.mul_le_mul_left n (by omega)
  exact_mod_cast hnat

end DuplicateRowsCols

end Papers.arxiv_2310_16715
